/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.RestrictedLikelihood.AverageInformation
import Mathlib.Tactic.Linarith

/-! # Invertibility and domain of the average-information step

The half-Gram representation on its own gives positive semidefiniteness.
The update is defined only at a full-rank, positive-definite model point
with independent *projected* covariance directions. It is not a feasibility
test for the next iterate.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eq. (46), Algorithm 3.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Probability.Statistics.LinearModel.AverageInformation

variable {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [Fintype r] [DecidableEq r]

/-- Each row contains the unprojected covariance direction `Aᵢ P y`.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eq. (46) and Section 5. -/
noncomputable def componentRows (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (y : n → ℝ) : Matrix r n ℝ :=
  Matrix.of fun i => A i *ᵥ (precision X (covarianceAt A σ) *ᵥ y)

/-- The matrix of projected directions. Its `i`th column is `P Aᵢ P y`,
so it discards the fixed-effect directions that the information cannot see.

Derived here to characterize nonsingularity from the covariance-metric Gram form.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Lemma 3 and Eq. (46). -/
noncomputable def projectedDirections (X : Matrix n p ℝ) (A : r → Matrix n n ℝ)
    (σ : r → ℝ) (y : n → ℝ) : Matrix n r ℝ :=
  precision X (covarianceAt A σ) * (componentRows X A σ y)ᵀ

/-- The trace-free half-Gram calculation of average information, with no
mean parameter or integration in the calculation. Its identification with
observed/Fisher information uses the full-rank covariance-model hypotheses.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eq. (46). -/
noncomputable def gramInformation (X : Matrix n p ℝ) (A : r → Matrix n n ℝ)
    (σ : r → ℝ) (y : n → ℝ) : Matrix r r ℝ :=
  (1 / 2 : ℝ) • (componentRows X A σ y * precision X (covarianceAt A σ) *
    (componentRows X A σ y)ᵀ)

/-- The trace-free calculation agrees with the mean of the observed
negative Hessian and its Gaussian expectation, independently of `b`.

Derived here by reusing the existing mixed-Hessian and expectation identity.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eqs. (41), (45)–(46). -/
theorem gramInformation_eq_average (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (hv : (covarianceAt A σ).PosDef) (hx : Function.Injective X.mulVec)
    (hs : ∀ i, (A i)ᵀ = A i) (y : n → ℝ) (b : p → ℝ) :
    gramInformation X A σ y = average X A σ y b :=
  (average_eq_gram X A σ hv hx hs y b).1.symm

omit [DecidableEq r] in
/-- The half Gram matrix can equivalently use the projected directions and
`V` as its positive definite metric, even when `P` is singular.

Derived here from `Pᵀ=P` and `P V P=P`.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Lemma 3 and Eq. (46). -/
theorem gramInformation_eq_projected (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (hv : (covarianceAt A σ).PosDef) (hx : Function.Injective X.mulVec) (y : n → ℝ) :
    let D := projectedDirections X A σ y
    gramInformation X A σ y = (1 / 2 : ℝ) • (Dᵀ * covarianceAt A σ * D) := by
  let P := precision X (covarianceAt A σ)
  let U := componentRows X A σ y
  obtain ⟨hT, _, hP, _⟩ := precision_properties hv hx
  change Pᵀ = P at hT
  change P * covarianceAt A σ * P = P at hP
  have h : (P * Uᵀ)ᵀ * covarianceAt A σ * (P * Uᵀ) = U * P * Uᵀ := by
    rw [transpose_mul, transpose_transpose, hT]
    calc _ = U * (P * covarianceAt A σ * P) * Uᵀ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hP]
  change (1 / 2 : ℝ) • (U * P * Uᵀ) = (1 / 2 : ℝ) • ((P * Uᵀ)ᵀ * covarianceAt A σ * (P * Uᵀ))
  rw [h]

/-- Nonsingularity holds exactly when the projected directions are linearly
independent, expressed as injectivity of multiplication by their column matrix.
Independence of the unprojected directions is not enough.

Derived here by testing the positive definite covariance-metric Gram form.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eq. (46) and Algorithm 3. -/
theorem gramInformation_unit_iff (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (hv : (covarianceAt A σ).PosDef) (hx : Function.Injective X.mulVec) (y : n → ℝ) :
    IsUnit (gramInformation X A σ y) ↔ Function.Injective (projectedDirections X A σ y).mulVec := by
  let D := projectedDirections X A σ y
  have h := gramInformation_eq_projected X A σ hv hx y
  change IsUnit (gramInformation X A σ y) ↔ Function.Injective D.mulVec
  constructor
  · intro hu u v huv
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    change projectedDirections X A σ y *ᵥ u = projectedDirections X A σ y *ᵥ v at huv
    simp only [h, smul_mulVec, ← mulVec_mulVec, huv]
  · intro hd
    have hp : (Dᵀ * covarianceAt A σ * D).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hv.conjTranspose_mul_mul_same hd
    rw [h, isUnit_iff_isUnit_det, det_smul]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).mul ((isUnit_iff_isUnit_det _).mp hp.isUnit)

/-- If two components coincide, the two matching rows of the half Gram
matrix agree. The covariance itself can still be positive definite.

Derived here by expanding the equal component rows of the Gram product.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eq. (46). -/
theorem gramInformation_det_zero_of_component_eq (X : Matrix n p ℝ) (A : r → Matrix n n ℝ)
    (σ : r → ℝ) (y : n → ℝ) {i j : r} (hij : i ≠ j) (he : A i = A j) :
    (gramInformation X A σ y).det = 0 := by
  let U := componentRows X A σ y
  let P := precision X (covarianceAt A σ)
  have hU : U i = U j := by
    change A i *ᵥ (P *ᵥ y) = A j *ᵥ (P *ᵥ y)
    rw [he]
  apply Matrix.det_zero_of_row_eq hij
  funext k
  change (1 / 2 : ℝ) * (U * P * Uᵀ) i k = (1 / 2 : ℝ) * (U * P * Uᵀ) j k
  simp only [Matrix.mul_apply, hU]

/-- Coefficient-wise evaluation of the REML score, using one quadratic form
and one trace per component.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Eq. (34). -/
noncomputable def scoreVector (X : Matrix n p ℝ) (A : r → Matrix n n ℝ)
    (σ : r → ℝ) (y : n → ℝ) : r → ℝ :=
  fun i => let P := precision X (covarianceAt A σ)
    (y ⬝ᵥ (P * A i * P) *ᵥ y - (P * A i).trace) / 2

/-- The evaluated score equals the vector of coordinate derivatives at a
full-column-rank, positive-definite model point.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Theorem 3, Eq. (34). -/
theorem scoreVector_eq_score (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (hv : (covarianceAt A σ).PosDef) (hx : Function.Injective X.mulVec) (y : n → ℝ) :
    scoreVector X A σ y = score X A σ y :=
  funext fun i => (score_eq X A σ hv hx y i).symm

/-- A guarded mathematical step. It returns no iterate if the covariance is
not positive definite, the design is rank deficient, a component is not
symmetric, or the information is singular. It does not test the proposed
iterate, and is a noncomputable specification rather than a numerical solver.

Derived here to distinguish inversion prerequisites from totalized defaults.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Algorithm 3. -/
noncomputable def rawStep? (X : Matrix n p ℝ) (A : r → Matrix n n ℝ)
    (σ : r → ℝ) (y : n → ℝ) : Option (r → ℝ) := by
  classical
  exact if (covarianceAt A σ).PosDef ∧ Function.Injective X.mulVec ∧
      (∀ i, (A i)ᵀ = A i) ∧ IsUnit (gramInformation X A σ y).det then
    some (σ + (gramInformation X A σ y)⁻¹ *ᵥ scoreVector X A σ y) else none

/-- At a regular model point with nonsingular information the returned option
is exactly the unique solution of the original scoring equation.

Derived here by substitution of the score and half-Gram identities.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Algorithm 3. -/
theorem rawStep_eq_some_iff (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (hv : (covarianceAt A σ).PosDef) (hx : Function.Injective X.mulVec) (hs : ∀ i, (A i)ᵀ = A i)
    (y : n → ℝ) (b : p → ℝ) (hu : IsUnit (gramInformation X A σ y).det) (next : r → ℝ) :
    rawStep? X A σ y = some next ↔ average X A σ y b *ᵥ (next - σ) = score X A σ y := by
  classical
  have hg := gramInformation_eq_average X A σ hv hx hs y b
  rw [rawStep?, ite_eq_left (show _ from ⟨hv, hx, hs, hu⟩), hg, scoreVector_eq_score X A σ hv hx y]
  simp only [Option.some.injEq, scoring_step_iff X A σ y b (hg ▸ hu) next]
  exact eq_comm

/-- Nonpositive-definite covariance is rejected, even if the totalized
log-determinant expression happens to return a finite real number.

Source: Zhu and Wathen, <https://arxiv.org/abs/1805.05188v1>, Section 2 and Algorithm 3. -/
theorem rawStep_none_of_not_posDef (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (y : n → ℝ) (h : ¬ (covarianceAt A σ).PosDef) : rawStep? X A σ y = none := by
  simp [rawStep?, h]

end MathlibExt.Probability.Statistics.LinearModel.AverageInformation
