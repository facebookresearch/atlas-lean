/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MathlibExt.Probability.Statistics.CovarianceMatrix

/-!
# Affine minimum mean-square-error estimation

For square-integrable real random vectors `X` and `Y` with positive definite observation
covariance, the slope is `Cov(X, Y) Cov(Y, Y)⁻¹` and the intercept matches the means.
This is an affine estimation result and needs no assumption on the joint law.

## References

* B. D. O. Anderson and J. B. Moore, [*Optimal Filtering*][anderson-moore], §5.2,
  Theorems 2.1 and 2.3 (nonsingular case).

[anderson-moore]: https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

variable {Ω ι κ η : Type*} [MeasurableSpace Ω]

/-- Coordinatewise expectation of a random vector. -/
noncomputable def vectorMean (μ : Measure Ω) (X : Ω → ι → ℝ) : ι → ℝ :=
  fun i ↦ μ[fun ω ↦ X ω i]

/-- The cross-covariance matrix, with rows indexed by `X` and columns by `Y`.
For `X = Y` this is the usual covariance matrix. -/
noncomputable def crossCovariance (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; μ]

variable [Fintype κ]

/-- The error vector of the affine predictor with slope `A` and intercept `b`. -/
def affineResidual (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    Ω → ι → ℝ := fun ω ↦ X ω - (A *ᵥ Y ω + b)

/-- The affine MMSE slope `Cov(X, Y) Cov(Y, Y)⁻¹`; its optimality requires nonsingular observation
covariance. -/
noncomputable def slope [DecidableEq κ] (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    Matrix ι κ ℝ := crossCovariance μ X Y * (crossCovariance μ Y Y)⁻¹

/-- The intercept of the affine MMSE predictor, chosen to match the target mean. -/
noncomputable def intercept [DecidableEq κ] (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    ι → ℝ := vectorMean μ X - slope μ X Y *ᵥ vectorMean μ Y

variable {μ : Measure Ω} {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}

private theorem memLp_mulVec (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (A : Matrix ι κ ℝ) (i : ι) : MemLp (fun ω ↦ (A *ᵥ Y ω) i) 2 μ :=
  memLp_finsetSum _ fun j _ ↦ (hY j).const_mul (A i j)

variable [IsProbabilityMeasure μ]

private theorem memLp_affineResidual (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (A : Matrix ι κ ℝ) (b : ι → ℝ) (i : ι) :
    MemLp (fun ω ↦ affineResidual X Y A b ω i) 2 μ :=
  (hX i).sub ((memLp_mulVec hY A i).add (memLp_const (b i)))

private theorem mean_affineResidual (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    vectorMean μ (affineResidual X Y A b) = vectorMean μ X - (A *ᵥ vectorMean μ Y + b) := by
  funext i
  change μ[fun ω ↦ X ω i - ((A *ᵥ Y ω) i + b i)] =
    μ[fun ω ↦ X ω i] - ((A *ᵥ vectorMean μ Y) i + b i)
  have hA := memLp_mulVec hY A i
  have hAb : MemLp (fun ω ↦ (A *ᵥ Y ω) i + b i) 2 μ := hA.add (memLp_const (b i))
  rw [integral_sub ((hX i).integrable one_le_two) (hAb.integrable one_le_two),
    integral_add (hA.integrable one_le_two) (integrable_const (b i))]
  simp only [integral_const, probReal_univ, one_smul, Matrix.mulVec, dotProduct, vectorMean]
  rw [integral_finsetSum _ fun j _ ↦ ((hY j).const_mul (A i j)).integrable one_le_two]
  simp only [integral_const_mul]

private theorem crossCovariance_affineResidual_left {Z : Ω → η → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hZ : ∀ k, MemLp (fun ω ↦ Z ω k) 2 μ) (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    crossCovariance μ (affineResidual X Y A b) Z =
      crossCovariance μ X Z - A * crossCovariance μ Y Z := by
  ext i k
  change cov[fun ω ↦ X ω i - ((A *ᵥ Y ω) i + b i), fun ω ↦ Z ω k; μ] =
    cov[fun ω ↦ X ω i, fun ω ↦ Z ω k; μ] - ∑ j, A i j * cov[fun ω ↦ Y ω j, fun ω ↦ Z ω k; μ]
  have hA := memLp_mulVec hY A i
  have hAb : MemLp (fun ω ↦ (A *ᵥ Y ω) i + b i) 2 μ := hA.add (memLp_const (b i))
  rw [covariance_fun_sub_left (hX i) hAb (hZ k),
    covariance_add_const_left (hA.integrable one_le_two)]
  change _ - cov[fun ω ↦ ∑ j, A i j * Y ω j, fun ω ↦ Z ω k; μ] = _
  rw [covariance_fun_sum_left (fun j ↦ (hY j).const_mul (A i j)) (hZ k)]
  simp only [covariance_const_mul_left]

variable [DecidableEq κ]

omit [IsProbabilityMeasure μ] in
private theorem slope_mul_crossCovariance (hYY : (crossCovariance μ Y Y).PosDef) :
    slope μ X Y * crossCovariance μ Y Y = crossCovariance μ X Y := by
  exact Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hYY.isUnit)

/-- The optimal affine residual has mean zero and is uncorrelated with each coordinate of the
observation vector. The target and observation are coordinatewise square-integrable, and the
observation covariance is positive definite. -/
theorem affineMMSE_orthogonality (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef) :
    let R₀ := affineResidual X Y (slope μ X Y) (intercept μ X Y)
    vectorMean μ R₀ = 0 ∧ crossCovariance μ R₀ Y = 0 := by
  dsimp only
  constructor
  · rw [mean_affineResidual hX hY, intercept, add_sub_cancel, sub_self]
  · rw [crossCovariance_affineResidual_left hX hY hY, slope_mul_crossCovariance hYY, sub_self]

end MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
