# Loneliness Spectra Above a Fixed Speed Set and Sharp Uniform Cutoffs `1/4` and `1/8` (Lean 4)

Standalone Lean 4 (`v4.36.0`) + Mathlib (`fc4f59e5`) Comparator package formalizing the Cantor-Bendixson derived-set hierarchy and exact core-uniform accumulation thresholds `1/4` and `1/8` for relative loneliness spectra $S_r(B)$ above an arbitrary fixed finite nonempty set $B \subset \mathbb{N}_{>0}$ (`https://doi.org/10.5281/zenodo.25771794`).

## Scope and Context

- **Global vs. fixed-core spectra:** The unrestricted global loneliness spectrum $\mathcal{S}(s)$ (where all speeds vary) and the global accumulation conjecture $D(\mathcal{S}(s)) \stackrel{?}{=} \mathcal{S}(s-1)$ were studied by Kravitz (2021), Giri and Kravitz (*Math. Proc. Cambridge Philos. Soc.* 180 (2026), 1-18, `arXiv:2304.01462`), Fan and Sun (`arXiv:2306.10417`), Jain and Kravitz (`arXiv:2411.12684`), and Trakulthongchai (`arXiv:2611.38398`). The unrestricted global conjecture remains open for $s \ge 4$ and is not claimed here.
- **Unconditional theorems proved here (`90` modules, zero `sorry`, zero `native_decide`, standard axioms only):**
  1. **Universal top-order collapse (`SpectraSurface.top_order_collapse`, `depth_r_singleton`, `depth_r_succ_empty`):** For every nonempty $B \subset \mathbb{N}_{>0}$ and every $r \ge 1$, $D^{r-1}(S_r(B)) = S_1(B)$, $D^r(S_r(B)) = \{\mathrm{ML}(B)\}$, and $D^{r+1}(S_r(B)) = \emptyset$.
  2. **All-depth failure one order lower (`SpectraSurface.counterexample_31_102`):** $31/102 \in D^{n+1}(S_{n+3}(\{2,7,8,12\})) \setminus S_2(\{2,7,8,12\})$ for every $n \ge 0$.
  3. **Exact `1/4` core-uniform cutoff at two remaining speeds (`SpectraSurface.quarter_uniform_cutoff`, `quarter_witness`):** For every $r \ge 3$, $D^{r-2}(S_r(B)) \cap (-\infty, z] = S_2(B) \cap (-\infty, z]$ holds for all nonempty $B \subset \mathbb{N}_{>0}$ iff $z \le 1/4$, with core-uniform failure witnesses arbitrarily close to $(1/4)^+$ persisting across all $r \ge 3$.
  4. **Exact `1/8` core-uniform cutoff at three remaining speeds (`Audit.uniform`, `Audit.witness`):** For every $r \ge 4$, $D^{r-3}(S_r(B)) \cap (-\infty, z] = S_3(B) \cap (-\infty, z]$ holds for all nonempty $B \subset \mathbb{N}_{>0}$ iff $z \le 1/8$, with core-uniform failure witnesses arbitrarily close to $(1/8)^+$ persisting across all $r \ge 4$.

## Verification

```bash
lake build Challenge Solution
```
