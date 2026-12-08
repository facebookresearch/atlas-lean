/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Profile likelihood of a single causal variant from association z-scores

Let `Z = (z_1, …, z_M)` be association z-scores at `M` SNPs whose pairwise
genotype correlations form a positive definite LD matrix `S` with `S_ii = 1`.
Under the single-causal-variant model with causal SNP `c` and non-centrality
`λ`, `Z ~ N(λ S e_c, S)` where `e_c` is the `c`-th standard basis vector.

This module defines the mean vector `causalMean` and log-likelihood `causalLogLik`
and proves `causalLogLik_profile`: the log-likelihood is maximized over `λ` at
`λ̂_c = z_c`, the profile log-likelihood is
`1/2 (-ZᵀS⁻¹Z + z_c²) - 1/2 log((2π)^M|S|)`, and for candidates `i, j` the
profile log-likelihood ratio is `1/2 (z_i² - z_j²)`.

The proof expands the Gaussian exponent to a quadratic in `λ` using
`S⁻¹(S e_c) = e_c` and `S_cc = 1`, splits the log-density into a normalizing
constant plus `-Q/2`, evaluates the constant via `Real.log_sqrt` and
`Real.log_pow`, and maximizes via `(λ - z_c)² ≥ 0`.

Sources: S. Chun, A. Casparino, N. A. Patsopoulos et al., "Limited statistical
evidence for shared genetic effects of eQTLs and autoimmune-disease-associated
loci in three major immune-cell types", Nature Genetics (2017), Online Methods,
"Joint likelihood mapping (JLIM)", https://doi.org/10.1038/ng.3795 (PMC5374036).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.SingleCausalProfileLikelihood

open Matrix WithLp MetaMathlibExt

/-- Mean vector `λ S e_c` of the z-scores under the single-causal-variant model
with causal SNP `c` and non-centrality `λ`: the LD matrix `S` applied to the
`c`-th standard basis vector, scaled by `λ`. -/
noncomputable def causalMean {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) (c : Fin M)
    (lam : ℝ) : EuclideanSpace ℝ (Fin M) :=
  lam • toEuclideanLin S (EuclideanSpace.single c 1)

/-- Log-likelihood `log L(Z; c, λ)` of the z-scores `Z` under the
single-causal-variant model with causal SNP `c` and non-centrality `λ`: the log
of the multivariate normal density with mean `causalMean S c lam` and covariance
`S`, reusing `multivariateGaussianPDFReal`. -/
noncomputable def causalLogLik {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (Z : EuclideanSpace ℝ (Fin M)) (c : Fin M) (lam : ℝ) : ℝ :=
  Real.log (multivariateGaussianPDFReal (causalMean S c lam) S Z)

/-- **Profile likelihood of a single causal variant** (Chun et al. 2017, JLIM).
For z-scores `Z` at `M` SNPs with positive definite LD matrix `S` (`S_ii = 1`),
the log-likelihood with causal SNP `c` is maximized over the non-centrality `λ`
at `λ̂_c = z_c`; the profile log-likelihood is
`1/2 (-ZᵀS⁻¹Z + z_c²) - 1/2 log((2π)^M|S|)`; and for candidates `i, j` the
profile log-likelihood ratio is `1/2 (z_i² - z_j²)`, so candidates are ranked by
their marginal χ² statistics. `Fin M` is finite, and `c : Fin M` forces `M > 0`.

Source: Chun et al., Nature Genetics (2017), Online Methods, "Joint likelihood
mapping (JLIM)", https://doi.org/10.1038/ng.3795. -/
public theorem causalLogLik_profile {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (hS : S.PosDef) (hdiag : ∀ i, S i i = 1) (Z : EuclideanSpace ℝ (Fin M))
    (c : Fin M) :
    (∀ lam : ℝ, causalLogLik S Z c lam ≤ causalLogLik S Z c (Z c)) ∧
      (causalLogLik S Z c (Z c) =
        1 / 2 * (-(ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z) + (Z c) ^ 2) -
          1 / 2 * Real.log ((2 * Real.pi) ^ M * |S.det|)) ∧
      ∀ i j : Fin M, causalLogLik S Z i (Z i) - causalLogLik S Z j (Z j) =
        1 / 2 * ((Z i) ^ 2 - (Z j) ^ 2) := by
  have hdet : 0 < S.det := hS.det_pos
  have hUnit : IsUnit S.det := hdet.ne'.isUnit
  have hInv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hUnit
  have hSymmInv : S⁻¹.IsSymm := (hS.isHermitian.inv).isSymm
  have hpi : 0 < (2 * Real.pi : ℝ) := by positivity
  have hcard : Fintype.card (Fin M) = M := Fintype.card_fin M
  have hC : Real.log (((√(2 * Real.pi)) ^ Fintype.card (Fin M))⁻¹ * (√S.det)⁻¹)
      = -1 / 2 * Real.log ((2 * Real.pi) ^ M * |S.det|) := by
    have hsqrt2pi : 0 < √(2 * Real.pi : ℝ) := Real.sqrt_pos.2 hpi
    have hsqdet : 0 < √S.det := Real.sqrt_pos.2 hdet
    have hpow : 0 < (√(2 * Real.pi : ℝ)) ^ Fintype.card (Fin M) := pow_pos hsqrt2pi _
    have hC1ne : ((√(2 * Real.pi : ℝ)) ^ Fintype.card (Fin M))⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt hpow)
    have hC2ne : (√S.det)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hsqdet)
    rw [Real.log_mul hC1ne hC2ne, Real.log_inv, Real.log_inv]
    rw [Real.log_pow]
    rw [Real.log_sqrt hpi.le, Real.log_sqrt hdet.le]
    rw [hcard]
    have h2pi_ne : (2 * Real.pi : ℝ) ^ M ≠ 0 := pow_ne_zero _ (ne_of_gt hpi)
    have habs_ne : |S.det| ≠ 0 := abs_ne_zero.mpr (ne_of_gt hdet)
    rw [Real.log_mul h2pi_ne habs_ne, Real.log_pow]
    rw [abs_of_pos hdet]
    ring
  have hEq : ∀ (c' : Fin M) (lam : ℝ),
      causalLogLik S Z c' lam
        = Real.log (((√(2 * Real.pi)) ^ Fintype.card (Fin M))⁻¹ * (√S.det)⁻¹)
          - ((ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z) - 2 * lam * (Z c') + lam ^ 2) / 2 := by
    intro c' lam
    have hMean : ofLp (causalMean S c' lam) = lam • (S *ᵥ Pi.single c' (1 : ℝ)) := by
      simp [causalMean, EuclideanSpace.single, PiLp.ofLp_single, Matrix.toLpLin_apply]
    have hTs : S⁻¹ *ᵥ (S *ᵥ Pi.single c' (1 : ℝ)) = Pi.single c' 1 := by
      calc S⁻¹ *ᵥ (S *ᵥ Pi.single c' 1)
          = (S⁻¹ * S) *ᵥ Pi.single c' (1 : ℝ) := by rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ Pi.single c' 1 := by rw [hInv]
        _ = Pi.single c' 1 := Matrix.one_mulVec _
    have hQuad : (ofLp (Z - causalMean S c' lam) ⬝ᵥ S⁻¹ *ᵥ ofLp (Z - causalMean S c' lam))
        = (ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z) - 2 * lam * (Z c') + lam ^ 2 := by
      have hzE : (ofLp Z) ⬝ᵥ Pi.single c' (1 : ℝ) = Z c' := by
        simp
      have hsE : (S *ᵥ Pi.single c' (1 : ℝ)) ⬝ᵥ Pi.single c' (1 : ℝ) = 1 := by
        have h1 : (S *ᵥ Pi.single c' (1 : ℝ)) ⬝ᵥ Pi.single c' (1 : ℝ)
            = (S *ᵥ Pi.single c' (1 : ℝ)) c' :=
          dotProduct_single_one _ _
        have h2 : (S *ᵥ Pi.single c' (1 : ℝ)) c' = S c' c' := by
          have hcol : S *ᵥ Pi.single c' (1 : ℝ) = S.col c' :=
            Matrix.mulVec_single_one S c'
          calc (S *ᵥ Pi.single c' (1 : ℝ)) c' = S.col c' c' := by rw [hcol]
            _ = S c' c' := rfl
        rw [h1, h2, hdiag c']
      have hsTz : (S *ᵥ Pi.single c' (1 : ℝ)) ⬝ᵥ S⁻¹ *ᵥ ofLp Z = Z c' := by
        have hsymm : (S *ᵥ Pi.single c' (1 : ℝ)) ⬝ᵥ S⁻¹ *ᵥ ofLp Z
            = (ofLp Z) ⬝ᵥ S⁻¹ *ᵥ (S *ᵥ Pi.single c' (1 : ℝ)) :=
          hSymmInv.dotProduct_mulVec_comm
        rw [hsymm, hTs, hzE]
      have hW : ofLp (Z - causalMean S c' lam)
          = ofLp Z - lam • (S *ᵥ Pi.single c' (1 : ℝ)) := by
        rw [WithLp.ofLp_sub, hMean]
      have hMw : S⁻¹ *ᵥ ofLp (Z - causalMean S c' lam)
          = S⁻¹ *ᵥ ofLp Z - lam • (S⁻¹ *ᵥ (S *ᵥ Pi.single c' (1 : ℝ))) := by
        rw [hW, Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [hMw, hW]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      rw [hTs, hzE, hsTz, hsE]
      ring
    have hCpos : 0 < ((√(2 * Real.pi : ℝ)) ^ Fintype.card (Fin M))⁻¹ * (√S.det)⁻¹ := by
      have hsqrt2pi : 0 < √(2 * Real.pi : ℝ) := Real.sqrt_pos.2 hpi
      have hsqdet : 0 < √S.det := Real.sqrt_pos.2 hdet
      have hpow : 0 < (√(2 * Real.pi : ℝ)) ^ Fintype.card (Fin M) := pow_pos hsqrt2pi _
      positivity
    have hCne : ((√(2 * Real.pi : ℝ)) ^ Fintype.card (Fin M))⁻¹ * (√S.det)⁻¹ ≠ 0 :=
      ne_of_gt hCpos
    have hexpne : Real.exp
        (-(ofLp (Z - causalMean S c' lam) ⬝ᵥ S⁻¹ *ᵥ ofLp (Z - causalMean S c' lam)) / 2)
        ≠ 0 :=
      (Real.exp_pos _).ne'
    unfold causalLogLik multivariateGaussianPDFReal
    rw [Real.log_mul hCne hexpne, Real.log_exp, hQuad]
    ring
  have hPart1 : ∀ lam : ℝ, causalLogLik S Z c lam ≤ causalLogLik S Z c (Z c) := by
    intro lam
    rw [hEq c lam, hEq c (Z c)]
    have hsq : 0 ≤ (lam - Z c) ^ 2 := sq_nonneg _
    have hexpand : (lam - Z c) ^ 2
        = lam ^ 2 - 2 * lam * (Z c) + (Z c) ^ 2 := by ring
    have hQle : (ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z) - 2 * (Z c) * (Z c) + (Z c) ^ 2
        ≤ (ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z) - 2 * lam * (Z c) + lam ^ 2 := by
      nlinarith [hsq, hexpand]
    set C := Real.log (((√(2 * Real.pi)) ^ Fintype.card (Fin M))⁻¹ * (√S.det)⁻¹)
    set Q0 := ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z
    linarith
  have hPart2 : causalLogLik S Z c (Z c) =
      1 / 2 * (-(ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z) + (Z c) ^ 2) -
        1 / 2 * Real.log ((2 * Real.pi) ^ M * |S.det|) := by
    rw [hEq c (Z c), hC]
    ring
  have hPart3 : ∀ i j : Fin M, causalLogLik S Z i (Z i) - causalLogLik S Z j (Z j) =
      1 / 2 * ((Z i) ^ 2 - (Z j) ^ 2) := by
    intro i j
    rw [hEq i (Z i), hEq j (Z j)]
    ring
  exact ⟨hPart1, hPart2, hPart3⟩

end Domains.Biology.StatisticalGenetics.SingleCausalProfileLikelihood
