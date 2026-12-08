/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.FiniteProjectiveConnectionReflexivity

/-!
# Actual finite-projective coevaluation is horizontal

Coevaluation is the native finite-projective tensor–Hom inverse
of the identity endomorphism. Its image under the actual dual/tensor
connection is zero because the induced Hom connection kills id.
Thus the native scalar coevaluation map intertwines the regular
derivation connection and the constructed tensor connection.
No flatness or coevaluation-horizontality field is an assumption.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w i

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

section Linear

variable (A : Type v) [CommRing A] (M : Type w) [AddCommGroup M] [Module A M]
  [Module.Finite A M] [Module.Projective A M]

/-- The actual coevaluation element is the native tensor–Hom preimage of id. -/
def coevaluation : Module.Dual A M ⊗[A] M :=
  (dualTensorHomEquiv A M M).symm (LinearMap.id : M →ₗ[A] M)

/-- The constructed coevaluation has its actual identity image under the native rank-one map. -/
@[simp]
theorem dualTensorHom_coevaluation : dualTensorHom A M M (coevaluation A M) = LinearMap.id :=
  dualTensorHom_dualTensorHomEquiv_symm _

/-- The native actual identity image uniquely determines the finite-projective coevaluation element. -/
theorem coevaluation_unique (x : Module.Dual A M ⊗[A] M)
    (hx : dualTensorHom A M M x = LinearMap.id) : x = coevaluation A M := by
  apply (dualTensorHomEquiv A M M).injective
  rw [coevaluation, LinearEquiv.apply_symm_apply]
  exact hx

/-- The actual scalar coevaluation map multiplies the native coevaluation element. -/
def coevaluationMap : A →ₗ[A] Module.Dual A M ⊗[A] M :=
  (LinearMap.id : A →ₗ[A] A).smulRight (coevaluation A M)

@[simp]
theorem coevaluationMap_apply (a : A) : coevaluationMap A M a = a • coevaluation A M := rfl

/-- The actual first triangle identity is the coefficient identity image of coevaluation. -/
theorem coevaluation_triangle (m : M) : dualTensorHom A M M (coevaluation A M) m = m := by
  simpa only [dualTensorHom_coevaluation, LinearMap.id_apply]

/-- A genuine finite basis expands the same native basis-free coevaluation element. -/
theorem coevaluation_eq_basis_sum {ι : Type i} [Fintype ι] (b : Module.Basis ι A M) :
    coevaluation A M = ∑ j : ι, b.coord j ⊗ₜ[A] b j := by
  apply (dualTensorHomEquiv A M M).injective
  rw [coevaluation, LinearEquiv.apply_symm_apply, map_sum]
  apply LinearMap.ext
  intro m
  simp only [LinearMap.id_apply, LinearMap.sum_apply, dualTensorHomEquiv_tmul,
    Module.Basis.coord_apply]
  exact (b.sum_repr m).symm

end Linear

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  [Module.Finite A M] [Module.Projective A M]

/-- The actual coevaluation is horizontal for every specified coefficient connection. -/
theorem coevaluation_horizontal (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c).map (coevaluation A M) = 0 := by
  apply (dualTensorHomEquiv A M M).injective
  rw [dualTensorHomEquiv_connection, coevaluation, LinearEquiv.apply_symm_apply,
    Induced.homConnection_endDerivative, Gauge.endDerivative_id, map_zero]

/-- The actual scalar coevaluation map preserves the regular and tensor coefficient connections. -/
theorem coevaluationMap_connection (D : Derivation k A A) (c : CoefficientConnection k A M D) (a : A) :
    coevaluationMap A M ((regularConnection k A D).map a) =
      (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c).map (coevaluationMap A M a) := by
  rw [coevaluationMap_apply, coevaluationMap_apply,
    (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c).leibniz,
    coevaluation_horizontal, smul_zero, add_zero]

/-- Actual coefficient curvature annihilates coevaluation without a flatness hypothesis. -/
theorem coevaluation_curvature_zero (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    CoefficientConnection.curvature k A (Module.Dual A M ⊗[A] M) D E
        (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c)
        (Induced.tensorConnection k A E (Induced.dualConnection k A E e) e)
        (Induced.tensorConnection k A ⁅D, E⁆ (Induced.dualConnection k A ⁅D, E⁆ r) r)
          (coevaluation A M) = 0 := by
  change (Induced.tensorConnection k A D (Induced.dualConnection k A D c) c).map
      ((Induced.tensorConnection k A E (Induced.dualConnection k A E e) e).map (coevaluation A M)) -
    (Induced.tensorConnection k A E (Induced.dualConnection k A E e) e).map
      ((Induced.tensorConnection k A D (Induced.dualConnection k A D c) c).map (coevaluation A M)) -
    (Induced.tensorConnection k A ⁅D, E⁆ (Induced.dualConnection k A ⁅D, E⁆ r) r).map (coevaluation A M) = 0
  rw [coevaluation_horizontal, coevaluation_horizontal, coevaluation_horizontal, map_zero, map_zero]
  simp only [sub_self, sub_zero]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
