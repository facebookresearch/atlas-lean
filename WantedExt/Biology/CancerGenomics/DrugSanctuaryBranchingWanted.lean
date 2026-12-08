/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching

/-!
# Backward equations and branching property of the drug-sanctuary model

Two statements about the population process of
`Domains.Biology.CancerGenomics.DrugSanctuaryBranching`, for parameters in the ranges of
`Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`, `m > 0`,
`0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`) and dummy variables `x ∈ [0, 1]⁴`:

* `isBackwardSolution_generatingFunction`: the generating functions `F_k(X; t)` of the lineages
  of one cell solve the backward equations (Eq. (4) of the source) from `x` on `[0, ∞)`.
* `populationGF_eq_prod`: at every time `t ≥ 0`, the generating function of the population
  started from counts `n₀` is `∏_k F_k(X; t) ^ n₀_k` (cells act independently).

The initial condition `F_k(X; 0) = x_k` is proved as
`Domains.Biology.CancerGenomics.DrugSanctuaryBranching.generatingFunction_zero`.

## References

* F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate
  the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142,
  <https://doi.org/10.1371/journal.pcbi.1004142>: Materials and Methods, Eq. (4), and S1 Text,
  section "Analysis", Eqs. (2)-(4) and (6).
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

open Set
open Domains.Biology.CancerGenomics.DrugSanctuaryBranching

/-- **Backward equations of the drug-sanctuary branching process.** For parameters in the
ranges of `Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`,
`m > 0`, `0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`) and dummy variables `x ∈ [0, 1]⁴`, the generating
functions `t ↦ (F_k(X; t))_k` of the lineages of one cell solve the backward equations from `x`
on `[0, ∞)`: they equal `x` at `t = 0`, are continuous on `[0, ∞)` and have right derivative
`backwardField P (F t)` at every `t ≥ 0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach", Eq. (4) and the initial
condition `F_{ij}(X; 0) = x_{ij}`; S1 Text, section "Analysis", Eqs. (2)-(4). -/
public theorem_wanted isBackwardSolution_generatingFunction (P : Params) (hP : P.IsValid)
    (x : CellType → ℝ) (hx : x ∈ Icc 0 1) :
    IsBackwardSolution P x (fun t k => generatingFunction P hP x k t)

/-- **Branching property of the drug-sanctuary model.** For parameters in the ranges of
`Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`, `m > 0`,
`0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`), dummy variables `x ∈ [0, 1]⁴`, initial counts `n₀` and a
time `t ≥ 0`, the generating function of the population started from `n₀` is the product
`∏_k F_k(X; t) ^ n₀_k` of the generating functions of the lineages of one cell.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" and "Generating function approach"; S1 Text,
section "Analysis", Eq. (6). -/
public theorem_wanted populationGF_eq_prod (P : Params) (hP : P.IsValid) (x : CellType → ℝ)
    (hx : x ∈ Icc 0 1) (n₀ : CellType → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    populationGF P hP x n₀ t = ∏ k, generatingFunction P hP x k t ^ n₀ k

end WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted
