/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFamilySubstitution

/-!
# Coordinates of coefficient-fixed Cartesian algebra maps

For a finite-basis augmented real algebra with nilpotent augmentation ideal, algebra maps
between its Cartesian tensor algebras that fix the coefficient inclusion are classified by
the images of the ordinary smooth coordinates. The inverse is extended Taylor evaluation.
The coordinate tuple of a composite is given by substitution into the second tuple.
-/

public section

noncomputable section

open scoped TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {b m n : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W]

/-- Real algebra maps between Cartesian tensor algebras that fix the coefficient inclusion. -/
abbrev CoefficientFixedMap (m b : ℕ) (W : Type*) [CommRing W] [Algebra ℝ W] :=
  {φ : F(m, W) →ₐ[ℝ] F(b, W) //
    φ.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight}

variable [Finite ι] (basis : Module.Basis ι ℝ W)
variable (α : W →ₐ[ℝ] ℝ) (k : ℕ) (hk : RingHom.ker α.toRingHom ^ (k + 1) = ⊥)

/-- For a finite basis and an augmentation with `(ker α)^(k+1) = 0`, restriction to the
smooth factor and evaluation on its ordinary coordinates classify coefficient-fixed maps.
The inverse extends Taylor evaluation while fixing the coefficient inclusion. -/
def coefficientFixedCoordinateEquiv : CoefficientFixedMap m b W ≃ (Fin m → F(b, W)) where
  toFun φ := familyCoordinateEquiv basis α k hk
    (φ.val.comp Algebra.TensorProduct.includeLeft)
  invFun u := ⟨evaluateFamilyTensor basis α k hk u,
    evaluateFamilyTensor_comp_includeRight basis α k hk u⟩
  left_inv φ := by
    apply Subtype.ext
    apply Algebra.TensorProduct.ext
    · rw [evaluateFamilyTensor_comp_includeLeft, ← familyCoordinateEquiv_symm_apply]
      exact (familyCoordinateEquiv basis α k hk).symm_apply_apply _
    · change (evaluateFamilyTensor basis α k hk _).comp _ = φ.val.comp _
      rw [evaluateFamilyTensor_comp_includeRight, φ.property]
  right_inv u := by
    change familyCoordinateEquiv basis α k hk
      ((evaluateFamilyTensor basis α k hk u).comp Algebra.TensorProduct.includeLeft) = u
    rw [evaluateFamilyTensor_comp_includeLeft, ← familyCoordinateEquiv_symm_apply]
    exact (familyCoordinateEquiv basis α k hk).apply_symm_apply _

/-- The coordinate tuple is read on the literal smooth generators tensored with `1`. -/
@[simp]
theorem coefficientFixedCoordinateEquiv_apply (φ : CoefficientFixedMap m b W) (i : Fin m) :
    coefficientFixedCoordinateEquiv basis α k hk φ i =
      φ.val (increment (0 : E(m)) i ⊗ₜ[ℝ] (1 : W)) := by
  change familyCoordinateEquiv basis α k hk (φ.val.comp _) i = _
  rw [familyCoordinateEquiv_apply]
  rfl

/-- The underlying map of the inverse is the extended Taylor evaluator. -/
@[simp]
theorem coefficientFixedCoordinateEquiv_symm_val (u : Fin m → F(b, W)) :
    ((coefficientFixedCoordinateEquiv basis α k hk).symm u).val =
      evaluateFamilyTensor basis α k hk u := by rfl

/-- Under the classifier, the identity has the ordinary coordinate tuple. -/
theorem coefficientFixedCoordinateEquiv_id :
    coefficientFixedCoordinateEquiv basis α k hk
      (⟨AlgHom.id ℝ F(b, W), AlgHom.id_comp _⟩ : CoefficientFixedMap b b W) =
      fun i ↦ increment (0 : E(b)) i ⊗ₜ[ℝ] (1 : W) := by
  funext i
  simp only [coefficientFixedCoordinateEquiv_apply, AlgHom.id_apply]

/-- Extension of the substituted tuple is the composite of the two extended maps. -/
theorem coefficientFixedCoordinateEquiv_symm_comp (u : Fin m → F(b, W)) (v : Fin n → F(m, W)) :
    (((coefficientFixedCoordinateEquiv basis α k hk).symm u).val).comp
        ((coefficientFixedCoordinateEquiv basis α k hk).symm v).val =
      ((coefficientFixedCoordinateEquiv basis α k hk).symm
        (fun i ↦ ((coefficientFixedCoordinateEquiv basis α k hk).symm u).val (v i))).val := by
  simp only [coefficientFixedCoordinateEquiv_symm_val]
  exact evaluateFamilyTensor_comp basis α k hk u basis k hk v

/-- Under the classifier, a composite has the coordinate tuple obtained by applying the
first algebra map to the coordinates of the second. -/
theorem coefficientFixedCoordinateEquiv_comp (φ : CoefficientFixedMap m b W)
    (ψ : CoefficientFixedMap n m W) :
    coefficientFixedCoordinateEquiv basis α k hk
      (⟨φ.val.comp ψ.val, by rw [AlgHom.comp_assoc, ψ.property, φ.property]⟩ :
        CoefficientFixedMap n b W) =
      fun i ↦ φ.val (coefficientFixedCoordinateEquiv basis α k hk ψ i) := by
  funext i
  simp only [coefficientFixedCoordinateEquiv_apply, AlgHom.comp_apply]

end SyntheticDifferentialGeometry.Cahiers
