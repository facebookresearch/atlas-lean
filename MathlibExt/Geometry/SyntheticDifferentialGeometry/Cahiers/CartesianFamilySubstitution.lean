/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFamilyTaylor

/-!
# Substitution of real Cartesian Taylor families

For an augmented commutative real coefficient algebra `W` with a finite basis and augmentation
ideal of vanishing `(k+1)`st power, Taylor evaluation extends to the tensor algebra by fixing
`W`. Composing two such extensions amounts to applying the first extension to the coordinate
tensors of the second. Those tensors can depend on the nilpotent coefficients, not just on
ordinary smooth maps of real Cartesian spaces.
-/

public section

noncomputable section

open scoped TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "S(" n ")" => smoothFunctions (EuclideanSpace ℝ (Fin n))
local notation "F(" n ", " W ")" => S(n) ⊗[ℝ] W

variable {b m n : ℕ} {W ι κ : Type*} [CommRing W] [Algebra ℝ W]
variable [Finite ι] (basis : Module.Basis ι ℝ W)
variable (α : W →ₐ[ℝ] ℝ) (k : ℕ) (hk : RingHom.ker α.toRingHom ^ (k + 1) = ⊥)
variable (coords : Fin m → F(b, W))

/-- Extend Taylor evaluation on `coords` from the smooth factor to the tensor algebra,
fixing the coefficient factor `W`. The supplied bound is `(ker α)^(k+1) = 0`. -/
def evaluateFamilyTensor : F(m, W) →ₐ[ℝ] F(b, W) :=
  Algebra.TensorProduct.lift (evaluateFamily basis α k hk coords)
    Algebra.TensorProduct.includeRight (fun _ _ ↦ Commute.all _ _)

/-- On a pure tensor, multiply the evaluated smooth function by the unchanged coefficient
embedded in the target tensor algebra. -/
@[simp]
theorem evaluateFamilyTensor_tmul (f : S(m)) (w : W) :
    evaluateFamilyTensor basis α k hk coords (f ⊗ₜ[ℝ] w) =
      evaluateFamily basis α k hk coords f * ((1 : S(b)) ⊗ₜ[ℝ] w) := by
  simp only [evaluateFamilyTensor, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.includeRight_apply]

/-- The extended map restricts to the original Taylor evaluator on the smooth factor. -/
@[simp]
theorem evaluateFamilyTensor_comp_includeLeft :
    (evaluateFamilyTensor basis α k hk coords).comp Algebra.TensorProduct.includeLeft =
      evaluateFamily basis α k hk coords := by
  apply Algebra.TensorProduct.lift_comp_includeLeft

/-- The extended map restricts to the canonical coefficient inclusion on the other factor. -/
@[simp]
theorem evaluateFamilyTensor_comp_includeRight :
    (evaluateFamilyTensor basis α k hk coords).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
  exact Algebra.TensorProduct.lift_comp_includeRight' _ _ _

variable [Finite κ] (basis' : Module.Basis κ ℝ W)
variable (l : ℕ) (hl : RingHom.ker α.toRingHom ^ (l + 1) = ⊥)
variable (next : Fin n → F(m, W))

/-- Evaluating a second formal family and then substituting the first one is Taylor evaluation
on the tuple of substituted tensors. Each evaluator may use its own finite basis and valid
nilpotence bound. -/
theorem evaluateFamilyTensor_comp_evaluateFamily :
    (evaluateFamilyTensor basis α k hk coords).comp (evaluateFamily basis' α l hl next) =
      evaluateFamily basis α k hk (fun i ↦ evaluateFamilyTensor basis α k hk coords (next i)) := by
  apply evaluateFamily_unique
  intro i
  simp only [AlgHom.comp_apply, evaluateFamily_coordinate]

/-- The same substitution law holds for the whole tensor algebra: the smooth coordinates
are substituted and the coefficient inclusion is fixed. -/
theorem evaluateFamilyTensor_comp :
    (evaluateFamilyTensor basis α k hk coords).comp (evaluateFamilyTensor basis' α l hl next) =
      evaluateFamilyTensor basis α k hk
        (fun i ↦ evaluateFamilyTensor basis α k hk coords (next i)) := by
  apply Algebra.TensorProduct.ext
  · simp only [AlgHom.comp_assoc, evaluateFamilyTensor_comp_includeLeft,
      evaluateFamilyTensor_comp_evaluateFamily]
  · change ((evaluateFamilyTensor basis α k hk coords).comp
        (evaluateFamilyTensor basis' α l hl next)).comp _ =
      (evaluateFamilyTensor basis α k hk
        (fun i ↦ evaluateFamilyTensor basis α k hk coords (next i))).comp _
    simp only [AlgHom.comp_assoc, evaluateFamilyTensor_comp_includeRight]

/-- Extending evaluation at the ordinary coordinate inclusions gives the identity tensor map. -/
theorem evaluateFamilyTensor_identity :
    evaluateFamilyTensor (b := b) basis α k hk
      (fun i ↦ increment (0 : EuclideanSpace ℝ (Fin b)) i ⊗ₜ[ℝ] (1 : W)) =
        AlgHom.id ℝ F(b, W) := by
  apply Algebra.TensorProduct.ext
  · simp only [evaluateFamilyTensor_comp_includeLeft, AlgHom.id_comp]
    symm
    apply evaluateFamily_unique
    intro i
    rfl
  · change (evaluateFamilyTensor (b := b) basis α k hk
        (fun i ↦ increment (0 : EuclideanSpace ℝ (Fin b)) i ⊗ₜ[ℝ] (1 : W))).comp _ =
      (AlgHom.id ℝ F(b, W)).comp _
    simp only [evaluateFamilyTensor_comp_includeRight, AlgHom.id_comp]

end SyntheticDifferentialGeometry.Cahiers
