/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.FiniteProjectiveDualTensorConnection

/-!
# The second coefficient duality triangle and dual coevaluation

The native transpose of a rank-one endomorphism is the rank-one
endomorphism obtained by exchanging the two factors and evaluating
the original module in its double dual. Native tensor induction
extends that formula to the basis-free coevaluation element. Its
transpose is id, so the same element gives the second triangle
and the actual coevaluation of the dual module. Finite projectivity
earns reflexivity and both tensor–Hom equivalences.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

section Linear

variable (A : Type v) [CommRing A] (M : Type w) [AddCommGroup M] [Module A M]
  [Module.Finite A M] [Module.Projective A M]

/-- Native exchange and double-dual evaluation retain the actual transpose of the rank-one map. -/
theorem dualTensorHom_transpose (x : Module.Dual A M ⊗[A] M) :
    dualTensorHom A (Module.Dual A M) (Module.Dual A M)
        (TensorProduct.map (Module.evalEquiv A M).toLinearMap LinearMap.id
          (TensorProduct.comm A (Module.Dual A M) M x)) =
      Module.Dual.transpose (R := A) (dualTensorHom A M M x) := by
  refine TensorProduct.inductionOn x (fun f m => ?_) (fun x y hx hy => ?_)
  · change dualTensorHom A (Module.Dual A M) (Module.Dual A M)
        (Module.Dual.eval A M m ⊗ₜ[A] f) =
      Module.Dual.transpose (R := A) (dualTensorHom A M M (f ⊗ₜ[A] m))
    exact (transpose_dualTensorHom f m).symm
  · simp only [map_add, hx, hy]

/-- The native coevaluation of the dual is obtained from the original coevaluation by exchange and evaluation. -/
theorem coevaluation_dual :
    coevaluation A (Module.Dual A M) =
      TensorProduct.map (Module.evalEquiv A M).toLinearMap LinearMap.id
        (TensorProduct.comm A (Module.Dual A M) M (coevaluation A M)) := by
  apply Eq.symm
  apply coevaluation_unique
  rw [dualTensorHom_transpose, dualTensorHom_coevaluation]
  rfl

/-- The actual second duality triangle holds on the original dual module. -/
theorem coevaluation_dual_triangle (f : Module.Dual A M) :
    dualTensorHom A (Module.Dual A M) (Module.Dual A M)
        (TensorProduct.map (Module.evalEquiv A M).toLinearMap LinearMap.id
          (TensorProduct.comm A (Module.Dual A M) M (coevaluation A M))) f = f := by
  rw [← coevaluation_dual, dualTensorHom_coevaluation]
  rfl

end Linear

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  [Module.Finite A M] [Module.Projective A M]

/-- The exchanged native coevaluation is horizontal for the dual and double-dual connections. -/
theorem coevaluation_dual_horizontal (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    (Induced.tensorConnection k A D
        (Induced.dualConnection k A D (Induced.dualConnection k A D c))
        (Induced.dualConnection k A D c)).map
      (TensorProduct.map (Module.evalEquiv A M).toLinearMap LinearMap.id
        (TensorProduct.comm A (Module.Dual A M) M (coevaluation A M))) = 0 := by
  rw [← coevaluation_dual]
  exact coevaluation_horizontal k A D (Induced.dualConnection k A D c)

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
