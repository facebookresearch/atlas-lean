/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.DualConnectionCoevaluation

/-!
# Tensor products of the actual finite-projective coevaluation

The native four-factor exchange and dual distribution map turn
two coevaluation elements into the coevaluation of the tensor
product. The proof uses the native rank-one tensor map equation
and tensor induction, then the injective finite-projective
tensor–Hom map. The resulting element is horizontal for the
actual dual of the induced tensor connection and that connection.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

section Linear

variable (A : Type v) [CommRing A]
  {M : Type w} [AddCommGroup M] [Module A M]
  {N : Type w'} [AddCommGroup N] [Module A N]

/-- Native exchange and dual distribution combine two coefficient duality tensors. -/
def coevaluationTensorPair (x : Module.Dual A M ⊗[A] M) (y : Module.Dual A N ⊗[A] N) :
    Module.Dual A (M ⊗[A] N) ⊗[A] (M ⊗[A] N) :=
  TensorProduct.map (TensorProduct.dualDistrib A M N) LinearMap.id
    (TensorProduct.tensorTensorTensorComm A (Module.Dual A M) M (Module.Dual A N) N (x ⊗ₜ[A] y))

theorem coevaluationTensorPair_add_left (x x' : Module.Dual A M ⊗[A] M)
    (y : Module.Dual A N ⊗[A] N) :
    coevaluationTensorPair A (x + x') y = coevaluationTensorPair A x y + coevaluationTensorPair A x' y := by
  simp only [coevaluationTensorPair, TensorProduct.add_tmul, map_add]

theorem coevaluationTensorPair_add_right (x : Module.Dual A M ⊗[A] M)
    (y y' : Module.Dual A N ⊗[A] N) :
    coevaluationTensorPair A x (y + y') = coevaluationTensorPair A x y + coevaluationTensorPair A x y' := by
  simp only [coevaluationTensorPair, TensorProduct.tmul_add, map_add]

/-- The native rank-one image of the combined tensor is the tensor product of the original rank-one maps. -/
theorem coevaluationTensorPair_image (x : Module.Dual A M ⊗[A] M) (y : Module.Dual A N ⊗[A] N) :
    dualTensorHom A (M ⊗[A] N) (M ⊗[A] N) (coevaluationTensorPair A x y) =
      TensorProduct.map (dualTensorHom A M M x) (dualTensorHom A N N y) := by
  refine TensorProduct.inductionOn x (fun f m => ?_) (fun x x' hx hx' => ?_)
  · refine TensorProduct.inductionOn y (fun g n => ?_) (fun y y' hy hy' => ?_)
    · simp only [coevaluationTensorPair, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply]
      exact (map_dualTensorHom f m g n).symm
    · rw [coevaluationTensorPair_add_right, map_add, map_add,
        TensorProduct.map_add_right, hy, hy']
  · rw [coevaluationTensorPair_add_left, map_add, map_add,
      TensorProduct.map_add_left, hx, hx']

variable [Module.Finite A M] [Module.Projective A M]
  [Module.Finite A N] [Module.Projective A N]

/-- The two native coevaluation elements give the actual coevaluation of the tensor product. -/
theorem coevaluation_tensor :
    coevaluation A (M ⊗[A] N) = coevaluationTensorPair A (coevaluation A M) (coevaluation A N) := by
  apply Eq.symm
  apply coevaluation_unique
  rw [coevaluationTensorPair_image, dualTensorHom_coevaluation, dualTensorHom_coevaluation]
  ext m n
  rfl

end Linear

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  [Module.Finite A M] [Module.Projective A M]
  [Module.Finite A N] [Module.Projective A N]

/-- The actual tensor coevaluation is horizontal for the tensor connection and its constructed dual. -/
theorem coevaluation_tensor_horizontal (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    (Induced.tensorConnection k A D
        (Induced.dualConnection k A D (Induced.tensorConnection k A D cM cN))
        (Induced.tensorConnection k A D cM cN)).map
      (coevaluationTensorPair A (coevaluation A M) (coevaluation A N)) = 0 := by
  rw [← coevaluation_tensor]
  exact coevaluation_horizontal k A D (Induced.tensorConnection k A D cM cN)

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
