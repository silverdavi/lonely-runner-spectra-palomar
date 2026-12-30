module

public import Spectra.Specification
public import Spectra.Last
public import Spectra.Counterexample
public import SpectraQuarter.Cutoff

@[expose] public section

open Set Filter Topology
noncomputable section

namespace SpectraSurface

open FixedCore Audit

private def mkCore (B : Finset ℕ) (hne : B.Nonempty) (h0 : 0 ∉ B) : Core :=
  ⟨B, hne, fun _ hv => Nat.pos_of_ne_zero fun hv0 => h0 (hv0 ▸ hv)⟩

private theorem isGreatest_levels_of_isOpt (C : Core) {y : ℝ} (h : IsOpt (f C) y) :
    IsGreatest (levels C.speeds) y := by
  let v0 : Fin 0 → ℕ := fun i => Fin.elim0 i
  have hU : C.speeds ∪ Finset.univ.image v0 = C.speeds := by simp
  have hG : (∃ t : ℝ, Good C (t • vec v0) y) ∧ (∀ t z : ℝ, Good C (t • vec v0) z → z ≤ y) := by
    obtain ⟨t, ht⟩ := h.2
    refine ⟨⟨t, by simpa [vec] using ht, fun i => Fin.elim0 i⟩, ?_⟩
    intro s z hz
    exact hz.1.trans (by simpa [vec] using h.1 s)
  have hg := (Audit.greatest C v0 y).mpr hG
  rwa [hU] at hg

theorem top_order_collapse (B : Finset ℕ) (hne : B.Nonempty) (h0 : 0 ∉ B) (n : ℕ) :
    derivedSet^[n] (scores B (n + 1)) = scores B 1 := by
  let C := mkCore B hne h0
  change derivedSet^[n] (scores C.speeds (n + 1)) = scores C.speeds 1
  rw [← Audit.extend, ← Audit.extend, ← Audit.limit]
  exact FixedCore.penultimate C n

theorem depth_r_singleton (B : Finset ℕ) (hne : B.Nonempty) (h0 : 0 ∉ B) (r : ℕ) :
    ∃ y : ℝ, IsGreatest (levels B) y ∧ derivedSet^[r] (scores B r) = {y} := by
  let C := mkCore B hne h0
  obtain ⟨y, hy⟩ := FixedCore.exists_opt (FixedCore.f_cont C) (FixedCore.f_period C)
  refine ⟨y, isGreatest_levels_of_isOpt C hy, ?_⟩
  change derivedSet^[r] (scores C.speeds r) = {y}
  rw [← Audit.extend, ← Audit.limit]
  exact FixedCore.last_level C r hy

theorem depth_r_succ_empty (B : Finset ℕ) (hne : B.Nonempty) (h0 : 0 ∉ B) (r : ℕ) :
    derivedSet^[r + 1] (scores B r) = ∅ := by
  let C := mkCore B hne h0
  change derivedSet^[r + 1] (scores C.speeds r) = ∅
  rw [← Audit.extend, ← Audit.limit]
  exact FixedCore.exhausted C r

theorem counterexample_31_102 (n : ℕ) :
    (31 / 102 : ℝ) ∈ derivedSet^[n + 1] (scores ({2, 7, 8, 12} : Finset ℕ) (n + 3)) \
      scores ({2, 7, 8, 12} : Finset ℕ) 2 := by
  have hC : ({2, 7, 8, 12} : Finset ℕ) = FixedCore.Example.C.speeds := rfl
  rw [hC, ← Audit.extend, ← Audit.extend, ← Audit.limit]
  exact FixedCore.Example.sharp n

theorem quarter_uniform_cutoff (r : ℕ) (hr : 3 ≤ r) (z : ℝ) :
    (∀ B : Finset ℕ, B.Nonempty → 0 ∉ B →
      ∀ y : ℝ, y ≤ z → (y ∈ derivedSet^[r - 2] (scores B r) ↔ y ∈ scores B 2)) ↔
    z ≤ 1 / 4 := by
  rw [← FixedCore.Quarter.cutoff r hr z]
  constructor
  · intro h D
    rw [Audit.limit, Audit.extend, Audit.extend]
    have hp : 0 ∉ D.speeds := fun bad => (D.pos _ bad).false
    ext y
    simp only [mem_inter_iff, mem_Iic]
    exact ⟨fun a => ⟨(h D.speeds D.ne hp y a.2).mp a.1, a.2⟩,
           fun a => ⟨(h D.speeds D.ne hp y a.2).mpr a.1, a.2⟩⟩
  · intro h B ne pos y hy
    let D := mkCore B ne pos
    have hh := h D
    rw [Audit.limit, Audit.extend, Audit.extend] at hh
    simpa only [D, mkCore, mem_inter_iff, mem_Iic, hy, and_true] using Set.ext_iff.mp hh y

theorem quarter_witness (z : ℝ) (hz : 1 / 4 < z) :
    ∃ (B : Finset ℕ) (y : ℝ), B.Nonempty ∧ 0 ∉ B ∧ 1 / 4 < y ∧ y < z ∧ y ∉ scores B 2 ∧
      ∀ r : ℕ, 3 ≤ r → y ∈ derivedSet^[r - 2] (scores B r) := by
  obtain ⟨n, hn, hz'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (FixedCore.Quarter.tendsto_Y.eventually (eventually_lt_nhds hz))).exists
  let D := FixedCore.Quarter.C n
  refine ⟨D.speeds, FixedCore.Quarter.Y n, D.ne, fun bad => (D.pos _ bad).false,
    by unfold FixedCore.Quarter.Y; linarith [FixedCore.Quarter.ep n], hz', ?_, ?_⟩
  · rw [← Audit.extend]
    exact FixedCore.Quarter.no_pair hn
  · intro r hr
    rw [← Audit.extend, ← Audit.limit]
    exact (FixedCore.Quarter.sharp hn r hr).1

end SpectraSurface
