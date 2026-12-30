module

public import Mathlib

/-!
# Loneliness spectra above a fixed speed set: top-order collapse, all-depth counterexample, and sharp uniform cutoffs 1/4 and 1/8

Statement-only specification surface importing Lean core and Mathlib only, phrased purely in terms
of finite unordered sets of positive integers (`Finset Nat`) and iterated Cantor-Bendixson derived
sets (`derivedSet^[j]`).

Scope and attribution:
- The global loneliness spectrum problem (where *all* speeds vary) and the global accumulation
  question `D(S(s)) =? S(s-1)` were introduced and studied by Kravitz (2021), Giri and Kravitz
  (Math. Proc. Cambridge Philos. Soc. 180 (2026), 1-18; arXiv:2304.01462), Fan and Sun
  (arXiv:2306.10417), Jain and Kravitz (arXiv:2411.12684), and Trakulthongchai (arXiv:2611.38398,
  two-runner spectrum). The unrestricted global question `D(S(s)) =? S(s-1)` remains open for
  `s >= 4` and is not claimed here.
- This package formalizes the *relative* fixed-core loneliness spectra `scores B r = S_r(B)` above
  an arbitrary fixed nonempty finite set `B` of positive integer speeds (extending Bonfioli's
  one-variable fixed-base maximum loneliness setting `doi:10.5281/zenodo.25723084`), proving:
  (1) universal top-order Cantor-Bendixson collapse `D^(r-1)(S_r(B)) = S_1(B)`,
      `D^r(S_r(B)) = {L(B)}`, and `D^(r+1)(S_r(B)) = empty`;
  (2) failure of naive one-step descent one order lower at every depth:
      `31/102 in D^(n+1)(S_(n+3)({2,7,8,12})) \ S_2({2,7,8,12})` for all `n >= 0`;
  (3) the exact core-uniform accumulation cutoff `z <= 1/4` for `D^(r-2)(S_r(B))` across all
      `r >= 3`, with core-uniform counterexample witnesses arbitrarily close to `(1/4)+`; and
  (4) the exact core-uniform accumulation cutoff `z <= 1/8` for `D^(r-3)(S_r(B))` across all
      `r >= 4`, with core-uniform counterexample witnesses arbitrarily close to `(1/8)+`.
-/

@[expose] public section

open Set Filter Topology
noncomputable section

namespace Audit

def levels (U : Finset ℕ) : Set ℝ :=
  {z | ∃ t ∈ Ico (0 : ℝ) 1, ∀ w ∈ U, ∀ m : ℤ, z ≤ |(w : ℝ) * t - m|}

def scores (B : Finset ℕ) (r : ℕ) : Set ℝ :=
  {y | ∃ V : Finset ℕ, V.card = r ∧ 0 ∉ V ∧ Disjoint V B ∧
      IsGreatest (levels (B ∪ V)) y}

theorem uniform (r : ℕ) (hr : r ≥ 4) (z : ℝ) :
    (∀ B : Finset ℕ, B.Nonempty → 0 ∉ B →
      ∀ y : ℝ, y ≤ z → (y ∈ derivedSet^[r - 3] (scores B r) ↔ y ∈ scores B 3)) ↔
    z ≤ 1 / 8 := by sorry

theorem witness (z : ℝ) (hz : 1 / 8 < z) :
    ∃ (B : Finset ℕ) (y : ℝ), B.Nonempty ∧ 0 ∉ B ∧ 1 / 8 < y ∧ y < z ∧ y ∉ scores B 3 ∧
      ∀ r : ℕ, 4 ≤ r → y ∈ derivedSet^[r - 3] (scores B r) := by sorry

end Audit

namespace SpectraSurface

open Audit

theorem top_order_collapse (B : Finset ℕ) (hne : B.Nonempty) (h0 : 0 ∉ B) (n : ℕ) :
    derivedSet^[n] (scores B (n + 1)) = scores B 1 := by sorry

theorem depth_r_singleton (B : Finset ℕ) (hne : B.Nonempty) (h0 : 0 ∉ B) (r : ℕ) :
    ∃ y : ℝ, IsGreatest (levels B) y ∧ derivedSet^[r] (scores B r) = {y} := by sorry

theorem depth_r_succ_empty (B : Finset ℕ) (hne : B.Nonempty) (h0 : 0 ∉ B) (r : ℕ) :
    derivedSet^[r + 1] (scores B r) = ∅ := by sorry

theorem counterexample_31_102 (n : ℕ) :
    (31 / 102 : ℝ) ∈ derivedSet^[n + 1] (scores ({2, 7, 8, 12} : Finset ℕ) (n + 3)) \
      scores ({2, 7, 8, 12} : Finset ℕ) 2 := by sorry

theorem quarter_uniform_cutoff (r : ℕ) (hr : 3 ≤ r) (z : ℝ) :
    (∀ B : Finset ℕ, B.Nonempty → 0 ∉ B →
      ∀ y : ℝ, y ≤ z → (y ∈ derivedSet^[r - 2] (scores B r) ↔ y ∈ scores B 2)) ↔
    z ≤ 1 / 4 := by sorry

theorem quarter_witness (z : ℝ) (hz : 1 / 4 < z) :
    ∃ (B : Finset ℕ) (y : ℝ), B.Nonempty ∧ 0 ∉ B ∧ 1 / 4 < y ∧ y < z ∧ y ∉ scores B 2 ∧
      ∀ r : ℕ, 3 ≤ r → y ∈ derivedSet^[r - 2] (scores B r) := by sorry

end SpectraSurface
