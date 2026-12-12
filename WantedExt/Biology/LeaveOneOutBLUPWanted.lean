/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.BOLTLMM
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.LeaveOneOutBLUPWanted

open Matrix MathlibExt.Biology.StatisticalGenetics.BOLTLMM

/-- The BLUP hat matrix `H = σ_g² K V⁻¹`, where `V = σ_g² K + σ_e² I` is `Model.V`; applied to
the residuals `y - X β̂` it gives the in-sample BLUP `Model.blup`. -/
noncomputable def hatMatrix {n : ℕ} (M : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  (M.σg2 • M.K) * M.V⁻¹

/-- The BLUP of individual `k`'s genetic value from the other individuals' entries of `r`:
`∑_{j ≠ k} σ_g² K k j ((V₋ₖ)⁻¹ r₋ₖ) j`, where `V₋ₖ` is `V` with row and column `k` deleted and
`r₋ₖ` is `r` without its entry `k`, which is not used; the variance components are those of `M`. -/
noncomputable def deletedBLUP {n : ℕ} (M : Model (n + 1)) (r : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  (fun j => M.σg2 * M.K k (k.succAbove j)) ⬝ᵥ
    ((M.V.submatrix k.succAbove k.succAbove)⁻¹ *ᵥ (r ∘ k.succAbove))

/-- **Leave-one-out BLUP from a single model fit.** For `N = n + 1` individuals, `M` holds
full-data fitted variance components.
Set `r = y - X β̂`, with `β̂ = M.gls X y`, and `H = σg² K V⁻¹`. The in-sample genetic BLUP
is `H r`. Holding `β̂` and both variance components fixed, the independently defined
prediction from the other `N - 1` individuals equals `(BLUP_k - H_kk r_k) / (1 - H_kk)`.
The denominator is positive.

The covariance assumptions are those of `Model`: positive semidefinite `K`, nonnegative
genetic variance and positive noise variance. The identity holds for any such fixed fitted
values, hence for REML estimates satisfying these conditions, and for every observed `y`.
It includes the source's model, with Gaussian SNP effects and noise and
`K = (1 / m) • (Z * Zᵀ)` for `m > 0`; no
additional genotype or distributional assumption is needed for this algebraic identity.

Source: X. Liu et al., "GBAT: a gene-based association test for robust detection of trans-gene
regulation", Genome Biology 21 (2020), 211, Methods, Eq. (2),
https://doi.org/10.1186/s13059-020-02120-1; J. Mefford et al., "Efficient Estimation and
Applications of Cross-Validated Genetic Predictions to Polygenic Risk Scores and Linear Mixed
Models", J. Comput. Biol. 27(4) (2020) 599–612, Methods, Eq. (7),
https://doi.org/10.1089/cmb.2019.0325. The source does not prove the positivity of `1 - H_kk`,
nor the identity at fixed parameters other than its REML estimates. -/
public theorem_wanted cvBLUP_eq {n p : ℕ} (M : Model (n + 1))
    (X : Matrix (Fin (n + 1)) (Fin p) ℝ)
    (y : Fin (n + 1) → ℝ) :
    let r := y - X *ᵥ M.gls X y
    let H := hatMatrix M
    let g := M.blup X y
    g = H *ᵥ r ∧
      (∀ k : Fin (n + 1), 0 < 1 - H k k ∧
        deletedBLUP M r k = (g k - H k k * r k) / (1 - H k k))

end WantedExt.Biology.StatisticalGenetics.LeaveOneOutBLUPWanted
