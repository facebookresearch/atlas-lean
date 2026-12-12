/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import MathlibExt.LinearAlgebra.Matrix.KyFanTrace
public import MathlibExt.Probability.Statistics.CompressedPrecision
public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Principal-component IVW for correlated instruments

Burgess, Zuber, Valdes-Marquez, Sun and Hopewell weight the genetic correlation matrix by
exposure associations divided by outcome standard errors, but weight the *regression* by the
inverse of the compressed **outcome covariance**, not the inverse of the weighted correlation.
Only the latter covariance in the retained space must be inverted. Exposure associations,
standard errors, correlations and hence loadings are fixed in the first-order probability model.

The estimator below follows the eigendecomposition in §3.3 (not a PCA of centered rows of the
weighted matrix). Repeated eigenvalues are allowed: at a tie the chosen orthonormal eigenbasis
specifies the estimator. The individual-data identity uses marginal, not joint, slopes and a
common residual error scale.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open MathlibExt.Probability.Finance.PortfolioVariance

namespace Domains.Biology.StatisticalGenetics.PrincipalComponentIVW

variable {J k : ℕ}

/-- For outcome standard errors `s` and variant correlations `ρ`, the outcome-association
covariance used by IVW is `Ωᵢⱼ = sᵢ sⱼ ρᵢⱼ`. The entry formula is defined for all real inputs;
the statistical interpretation takes positive standard errors and a correlation matrix.

Sources:
Burgess et al., *Genetic Epidemiology* 41 (2017), §1.2, equation (2), DOI 10.1002/gepi.22077. -/
def outcomeCov (s : Fin J → ℝ) (ρ : Matrix (Fin J) (Fin J) ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  .of fun i j => s i * s j * ρ i j

/-- For exposure associations `x`, outcome standard errors `s` and correlations `ρ`, the
weighted matrix for unscaled PCA has entries `(xᵢ/sᵢ)(xⱼ/sⱼ)ρᵢⱼ`. Division by zero gives
zero by convention; in the model standard errors are positive.

Sources:
Burgess et al. (2017), §3.3, weighted matrix preceding equation (3), DOI 10.1002/gepi.22077. -/
noncomputable def weightedCorrelation (x s : Fin J → ℝ) (ρ : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (Fin J) (Fin J) ℝ := .of fun i j => (x i / s i) * (x j / s j) * ρ i j

/-- If `ρⱼⱼ = 1`, the `j`th diagonal of the weighted correlation matrix is the ordinary IVW
weight `xⱼ²/sⱼ²`, also at zero standard error under totalized division.

Sources:
Burgess et al. (2017), §3.3, DOI 10.1002/gepi.22077. -/
theorem weightedCorrelation_diag (x s : Fin J → ℝ) (ρ : Matrix (Fin J) (Fin J) ℝ) (j : Fin J)
    (hj : ρ j j = 1) : weightedCorrelation x s ρ j j = ivwWeight x s j := by
  simp only [weightedCorrelation, of_apply, hj, mul_one, ivwWeight, ← sq, div_pow]

/-- Weighting a symmetric real variant correlation matrix on both sides by `xᵢ/sᵢ` produces
a Hermitian matrix. No sign or rank assumption is needed for symmetry.

Sources:
Derived from Burgess et al. (2017), §3.3, DOI 10.1002/gepi.22077. -/
theorem weightedHermitian (x s : Fin J → ℝ) {ρ : Matrix (Fin J) (Fin J) ℝ}
    (hr : ρ.IsSymm) : (weightedCorrelation x s ρ).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  exact IsSymm.ext fun i j => by simp [weightedCorrelation, hr.apply i j, mul_comm]

/-- For symmetric `ρ` and `k ≤ J`, the columns of `Wₖ` are the first `k` orthonormal
eigenvectors of `Ψᵢⱼ = (xᵢ/sᵢ)(xⱼ/sⱼ)ρᵢⱼ`, in nonincreasing eigenvalue order. At a tie the
chosen eigenframe fixes a basis. This definition includes the empty and full frames.

Sources:
Burgess et al. (2017), §3.3, eigendecomposition before equation (3), DOI 10.1002/gepi.22077. -/
noncomputable def pcLoadings (x s : Fin J → ℝ) {ρ : Matrix (Fin J) (Fin J) ℝ}
    (hr : ρ.IsSymm) (hk : k ≤ J) : Matrix (Fin J) (Fin k) ℝ :=
  (weightedHermitian x s hr).leadingFrame hk

/-- Given symmetric `ρ`, exposure associations `x`, standard errors `s` and a cutoff `t`,
choose the least `k ≤ J` for which the trace of `Wₖᵀ Ψ Wₖ` exceeds `t` times the trace of `Ψ`;
use `J` if there is no such `k`. When `Ψ` is positive semidefinite with positive trace, the
trace ratio is the fraction of weighted variance explained by the first `k` components.

Sources:
Burgess et al. (2017), §3.3 and Appendix A.1 (strict 99% cutoff example), DOI 10.1002/gepi.22077. -/
noncomputable def componentCount (x s : Fin J → ℝ) {ρ : Matrix (Fin J) (Fin J) ℝ}
    (hr : ρ.IsSymm) (t : ℝ) : Fin (J + 1) := by
  classical
  let A := weightedCorrelation x s ρ
  let counts := Finset.univ.filter fun n : Fin (J + 1) =>
    let W := pcLoadings x s hr (Nat.le_of_lt_succ n.isLt)
    t * A.trace < (Wᵀ * A * W).trace
  exact if hn : counts.Nonempty then counts.min' hn else Fin.last J

/-- For symmetric `Ψ` of positive trace and `t < 1`, the selected count is the least `k` with
`tr(Wₖᵀ Ψ Wₖ) > t tr(Ψ)`, so the fallback is not used. The trace comparison itself does not
require positive semidefiniteness. When `Ψ` is also positive semidefinite, the trace ratio
is the fraction of weighted variance explained.

Sources:
Derived here from Burgess et al. (2017), §3.3 and Appendix A.1, DOI 10.1002/gepi.22077. -/
theorem componentCount_isLeast (x s : Fin J → ℝ) {ρ : Matrix (Fin J) (Fin J) ℝ}
    (hr : ρ.IsSymm) {t : ℝ} (ht : t < 1) (htr : 0 < (weightedCorrelation x s ρ).trace) :
    IsLeast {n : Fin (J + 1) | let W := pcLoadings x s hr (Nat.le_of_lt_succ n.isLt)
      t * (weightedCorrelation x s ρ).trace < (Wᵀ * weightedCorrelation x s ρ * W).trace}
      (componentCount x s hr t) := by
  classical
  let A := weightedCorrelation x s ρ
  let mass (n : Fin (J + 1)) :=
    let W := pcLoadings x s hr (Nat.le_of_lt_succ n.isLt)
    (Wᵀ * A * W).trace
  let counts := Finset.univ.filter fun n => t * A.trace < mass n
  have hfull : mass (Fin.last J) = A.trace := by
    let U := pcLoadings x s hr (le_refl J)
    have hU : Uᵀ * U = 1 := (weightedHermitian x s hr).leadingFrame_orthonormal _
    change (Uᵀ * A * U).trace = A.trace
    rw [trace_mul_cycle, mul_eq_one_comm.mp hU, Matrix.one_mul]
  have hex : counts.Nonempty := ⟨Fin.last J, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [hfull]; exact mul_lt_of_lt_one_left htr ht⟩⟩
  have hs : componentCount x s hr t = counts.min' hex := dite_eq_left hex
  rw [hs]
  exact ⟨(Finset.mem_filter.mp (counts.min'_mem hex)).2,
    fun i hi => counts.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

/-- For vectors of associations `x,y` and outcome covariance `V`, the correlated IVW slope
through the origin is `(xᵀ V⁻¹ y)/(xᵀ V⁻¹ x)`. The ordinary estimator requires invertible
covariance and nonzero information; the totalized expression is zero at zero information.

Sources:
Burgess et al. (2017), §1.2, equation (2), DOI 10.1002/gepi.22077. -/
noncomputable def correlatedIVW (x y : Fin J → ℝ) (V : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  (x ⬝ᵥ (V⁻¹ *ᵥ y)) / (x ⬝ᵥ (V⁻¹ *ᵥ x))

open MathlibExt.Probability.Statistics.GeneralizedLeastSquares in
/-- The scalar correlated-IVW ratio is the single coordinate of the GLS fit with one column
`x`, response `y`, and covariance `V`. The identity holds also at singular covariance or zero
information, since both formulas use totalized inverses.

Sources:
Burgess et al. (2017), §1.2, equation (2), DOI 10.1002/gepi.22077. -/
theorem correlatedIVW_eq_gls (x y : Fin J → ℝ) (V : Matrix (Fin J) (Fin J) ℝ) :
    correlatedIVW x y V = (glsMatrix (replicateCol Unit x) V *ᵥ y) () := by
  simp only [correlatedIVW, glsMatrix, transpose_replicateCol, Matrix.mul_assoc,
    ← replicateCol_mulVec, replicateCol_apply, inv_subsingleton,
    Ring.inverse_eq_inv, ← mulVec_mulVec, mulVec_diagonal, replicateRow_mulVec_eq_const,
    Function.const_apply, div_eq_inv_mul]

/-- With uncorrelated variants and positive outcome standard errors, the correlated-IVW slope
reduces to the ordinary IVW estimator. Zero exposure information gives zero on both sides.

Sources:
Burgess et al. (2017), §1.2, equations (1) and (2), DOI 10.1002/gepi.22077. -/
theorem correlatedIVW_uncorrelated (x y s : Fin J → ℝ) (hs : ∀ i, 0 < s i) :
    correlatedIVW x y (outcomeCov s 1) = ivw x y s := by
  have hi : (outcomeCov s 1)⁻¹ = diagonal (fun i => (s i ^ 2)⁻¹) := by
    apply inv_eq_right_inv
    ext i j
    rw [mul_diagonal]
    by_cases hij : i = j
    · subst j
      simp [outcomeCov, ← sq, (hs i).ne']
    · simp [outcomeCov, Matrix.one_apply_ne hij]
  simp only [correlatedIVW, hi, ivw, ivwWeight, dotProduct, mulVec_diagonal]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- For `k ≤ J`, symmetric variant correlations `ρ`, fixed exposure slopes `x`, outcome slopes
`y` and outcome standard errors `s`, PCA-IVW is `(xᵀ P y)/(xᵀ P x)`, where
`P = Wₖ (Wₖᵀ Ω Wₖ)⁻¹ Wₖᵀ`, `Ωᵢⱼ = sᵢsⱼρᵢⱼ`, and `Wₖ` retains the leading eigenvectors of
`((xᵢ/sᵢ)(xⱼ/sⱼ)ρᵢⱼ)`. In the statistical application standard errors are positive, the
retained covariance is nonsingular and the information is nonzero. Zero information, including
an empty retained frame, gives zero under totalized division.

Sources:
Burgess et al. (2017), §3.3, equation (3), DOI 10.1002/gepi.22077. -/
noncomputable def pcIVW (x y s : Fin J → ℝ) {ρ : Matrix (Fin J) (Fin J) ℝ}
    (hr : ρ.IsSymm) (hk : k ≤ J) : ℝ :=
  let P := compressedPrecision (pcLoadings x s hr hk) (outcomeCov s ρ)
  (x ⬝ᵥ (P *ᵥ y)) / (x ⬝ᵥ (P *ᵥ x))

variable (x s : Fin J → ℝ) {ρ : Matrix (Fin J) (Fin J) ℝ} (hr : ρ.IsSymm) (hk : k ≤ J)

local notation "Wₖ" => pcLoadings x s hr hk
local notation "V₀" => outcomeCov s ρ
local notation "Pₖ" => compressedPrecision Wₖ V₀

/-- For symmetric `ρ` and `k ≤ J`, PCA-IVW is exactly the correlated-IVW slope computed from
`Wₖᵀ x`, `Wₖᵀ y` and `Wₖᵀ Ω Wₖ`. The identity also holds under totalized inversion and division.

Sources:
Burgess et al. (2017), §3.3, equation (3), DOI 10.1002/gepi.22077. -/
theorem pcIVW_eq_compressed (y : Fin J → ℝ) :
    pcIVW x y s hr hk = correlatedIVW (Wₖᵀ *ᵥ x) (Wₖᵀ *ᵥ y) (Wₖᵀ * V₀ * Wₖ) := by
  simp only [pcIVW, correlatedIVW, dotProduct_compressedPrecision_mulVec]

/-- Retaining all components for symmetric variant correlations gives the original
correlated-IVW slope for every pair of real association vectors and every vector of standard
errors. The change-of-basis identity respects the totalized conventions in singular cases.

Sources:
derived here from Burgess et al. (2017), equations (2) and (3), DOI 10.1002/gepi.22077. -/
theorem pcIVW_full (y : Fin J → ℝ) : pcIVW x y s hr (le_refl J) = correlatedIVW x y V₀ := by
  have h := (weightedHermitian x s hr).leadingFrame_orthonormal (le_refl J)
  simp only [pcIVW, correlatedIVW, pcLoadings,
    compressedPrecision_eq_inv_of_isUnit_det (isUnit_det_of_left_inverse h)]

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]

/-- On a probability space, fix `x,s`, symmetric `ρ` and `k ≤ J`. If the outcome associations
are `θ xⱼ + εⱼ` with integrable mean-zero errors, and the retained information `d = xᵀ P x` is
nonzero, the mean of the PCA-IVW estimate is `θ`. This is not an unconditional unbiasedness
claim for noisy or outcome-selected exposure associations.

Sources:
Derived here for the fixed-design model of Burgess et al. (2017), §3.3, equation (3),
DOI 10.1002/gepi.22077. -/
theorem integral_pcIVW (θ : ℝ) (ε : Fin J → S → ℝ) (hε : ∀ i, Integrable (ε i) μ)
    (hzero : ∀ i, ∫ ω, ε i ω ∂μ = 0) (hd : x ⬝ᵥ (Pₖ *ᵥ x) ≠ 0) :
    ∫ ω, pcIVW x (fun i => θ * x i + ε i ω) s hr hk ∂μ = θ := by
  let Y (i : Fin J) (ω : S) := θ * x i + ε i ω
  have hY (i) : Integrable (Y i) μ := (integrable_const _).add (hε i)
  have hm (i) : ∫ ω, Y i ω ∂μ = θ * x i := by
    simp only [Y, integral_add (integrable_const _) (hε i), integral_const, hzero,
      add_zero, probReal_univ, one_smul]
  let a := x ᵥ* Pₖ
  let d := x ⬝ᵥ (Pₖ *ᵥ x)
  have hdx : a ⬝ᵥ x = d := (dotProduct_mulVec x Pₖ x).symm
  change (∫ ω, (x ⬝ᵥ (Pₖ *ᵥ fun i => Y i ω)) / d ∂μ) = θ
  simp_rw [dotProduct_mulVec]
  change (∫ ω, (∑ i, a i * Y i ω) / d ∂μ) = θ
  rw [integral_div, integral_finsetSum _ fun i _ => (hY i).const_mul _]
  simp only [integral_const_mul, hm]
  change (a ⬝ᵥ (θ • x)) / d = θ
  rw [dotProduct_smul, smul_eq_mul, hdx, mul_div_cancel_right₀ _ hd]

/-- On a probability space, fix `x,s`, symmetric `ρ` and `k ≤ J`. If outcome associations
are square integrable with covariance `Ωᵢⱼ = sᵢsⱼρᵢⱼ`, the actual variance of the PCA-IVW slope
is `(x̃ᵀ Ω̃⁻¹ x̃)⁻¹`, where `x̃ = Wₖᵀ x` and `Ω̃ = Wₖᵀ Ω Wₖ`. No restriction on their means is
needed. The equality extends to zero information under the totalized convention.

Sources:
Burgess et al. (2017), Appendix A.1, fixed-effect PCA standard error;
variance identity derived here, DOI 10.1002/gepi.22077. -/
theorem variance_pcIVW (Y : Fin J → S → ℝ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hcov : ∀ i j, cov[Y i, Y j; μ] = V₀ i j) :
    Var[fun ω => pcIVW x (fun i => Y i ω) s hr hk; μ] =
      ((Wₖᵀ *ᵥ x) ⬝ᵥ ((Wₖᵀ * V₀ * Wₖ)⁻¹ *ᵥ (Wₖᵀ *ᵥ x)))⁻¹ := by
  let P := Pₖ
  let d := x ⬝ᵥ (P *ᵥ x)
  have hV : V₀ᵀ = V₀ := IsSymm.ext fun i j => by simp [outcomeCov, hr.apply i j, mul_comm]
  have hP : Pᵀ = P := by
    simp only [P, compressedPrecision, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      hV, Matrix.mul_assoc]
  have ha : x ᵥ* P = P *ᵥ x := by rw [← mulVec_transpose, hP]
  have hquad : (x ᵥ* P) ⬝ᵥ (V₀ *ᵥ (x ᵥ* P)) = d := by
    calc _ = (x ᵥ* P) ⬝ᵥ (V₀ *ᵥ (P *ᵥ x)) := congrArg (fun a => (x ᵥ* P) ⬝ᵥ (V₀ *ᵥ a)) ha
         _ = x ⬝ᵥ ((P * V₀ * P) *ᵥ x) := by simp only [← dotProduct_mulVec, ← mulVec_mulVec]
         _ = d := by rw [show P * V₀ * P = P from compressedPrecision_mul_mul_self _ _]
  have hC : covMatrix μ Y = V₀ := Matrix.ext hcov
  rw [← dotProduct_compressedPrecision_mulVec]
  have he (ω : S) : pcIVW x (fun i => Y i ω) s hr hk = d⁻¹ * ∑ i, (x ᵥ* P) i * Y i ω := by
    change (x ⬝ᵥ (P *ᵥ fun i => Y i ω)) / d = _
    rw [dotProduct_mulVec, div_eq_inv_mul]
    rfl
  simp_rw [he]
  rw [variance_const_mul, portfolio_variance_eq_dotProduct_mulVec hY, hC, hquad]
  change d⁻¹ ^ 2 * d = d⁻¹
  by_cases hd : d = 0
  · simp [hd]
  · field_simp

/-- For individual observations `X,Y` and an instrument matrix `Z` with invertible Gram matrix
`H = Zᵀ Z`, let `D = diag(Hⱼⱼ)`. With marginal slopes `D⁻¹ Zᵀ X, D⁻¹ Zᵀ Y` and the common-scale
covariance `v D⁻¹ H D⁻¹`, `v > 0`, correlated IVW equals the 2SLS ratio formed with
`Z H⁻¹ Zᵀ`. Centered data give the intercept-adjusted interpretation. A zero first-stage sum
of squares gives zero on both sides by convention; arbitrary marginal standard errors do not
satisfy the common-scale assumption merely by coming from the same sample.

Sources:
Burgess et al. (2017), equation (2) and Appendix A.2; common-scale marginal-slope
identity derived here, DOI 10.1002/gepi.22077. -/
theorem correlatedIVW_eq_twoStage {N : ℕ} (Z : Matrix (Fin N) (Fin J) ℝ) (X Y : Fin N → ℝ)
    (hZ : IsUnit (Zᵀ * Z)) {v : ℝ} (hv : 0 < v) :
    let H := Zᵀ * Z
    let D := diagonal H.diag
    let L := D⁻¹
    correlatedIVW (L *ᵥ (Zᵀ *ᵥ X)) (L *ᵥ (Zᵀ *ᵥ Y)) (v • (L * H * L)) =
      (X ⬝ᵥ ((Z * H⁻¹ * Zᵀ) *ᵥ Y)) / (X ⬝ᵥ ((Z * H⁻¹ * Zᵀ) *ᵥ X)) := by
  intro H D L
  have hps : H.PosSemidef := by simpa [H] using posSemidef_conjTranspose_mul_self Z
  have hpd := hps.posDef_iff_isUnit.mpr hZ
  have hD : IsUnit D := (Matrix.PosDef.diagonal fun i => hpd.diag_pos (i := i)).isUnit
  have hL : IsUnit L.det := (isUnit_iff_isUnit_det L).mp (isUnit_nonsing_inv_iff.mpr hD)
  have ht : Lᵀ = L := by simp [L, D, transpose_nonsing_inv]
  let : Invertible v := invertibleOfNonzero hv.ne'
  have hi : (v • H)⁻¹ = v⁻¹ • H⁻¹ := by
    rw [Matrix.inv_smul H v ((isUnit_iff_isUnit_det _).mp hZ), invOf_eq_inv]
  have hb (a b : Fin J → ℝ) : (L *ᵥ a) ⬝ᵥ ((v • (L * H * L))⁻¹ *ᵥ (L *ᵥ b)) =
      v⁻¹ * (a ⬝ᵥ (H⁻¹ *ᵥ b)) := by
    have h := dotProduct_compressedPrecision_mulVec L (v • H) a b
    rw [compressedPrecision_eq_inv_of_isUnit_det hL, ht, Matrix.mul_smul, Matrix.smul_mul,
      hi, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
    exact h.symm
  have hz (A B : Fin N → ℝ) : A ⬝ᵥ ((Z * H⁻¹ * Zᵀ) *ᵥ B) =
      (Zᵀ *ᵥ A) ⬝ᵥ (H⁻¹ *ᵥ (Zᵀ *ᵥ B)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec A Z, ← mulVec_transpose Z A]
  rw [correlatedIVW, hb, hb, hz, hz, mul_div_mul_left _ _ (inv_ne_zero hv.ne')]

end Domains.Biology.StatisticalGenetics.PrincipalComponentIVW
