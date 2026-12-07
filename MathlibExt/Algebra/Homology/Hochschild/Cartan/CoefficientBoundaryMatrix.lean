/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientExtension

/-!
# The coefficient boundary matrix and contraction anticommutation

The actual native derivation coefficient complex has diagonal ordinary
Hochschild boundaries. Its lower-left boundary is minus contraction:
only the last coefficient face contributes. Tensor distribution proves
this matrix equation, and the native boundary square then earns
b e + e b = 0 in every degree.

No anticommutation law is accepted as an input field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open MathlibExt.LinearAlgebra
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientExtension

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local notation "W" => (baseComplex k A M).X

/-- The actual coefficient corner of any native extension face. -/
def corner (D : Derivation k A A) (n : ℕ) (i : Fin (n + 2)) : W (n + 1) →ₗ[k] W n :=
  (coefficientProjection k A M D n).comp
    (((NonUnital.face (leftAction k A M D) (rightAction k A M) (actions_commute k A M D) n i).hom).comp
      (coefficientInclusion k A M D (n + 1)))

/-- Every non-last native face has zero coefficient derivative corner. -/
theorem corner_castSucc (D : Derivation k A A) (n : ℕ) (i : Fin (n + 1)) :
    corner k A M D n i.castSucc = 0 := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [corner, coefficientInclusion, coefficientProjection, TensorProduct.map_tmul,
      NonUnital.face_first_tprod, rightAction, FirstOrder.lift]
  · simp [corner, coefficientInclusion, coefficientProjection, TensorProduct.map_tmul,
      NonUnital.face_inner_tprod]

/-- The native last coefficient corner has the actual derivation action. -/
theorem corner_last_tprod (D : Derivation k A A) (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    corner k A M D n (Fin.last (n + 1)) (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      D (a (Fin.last n)) • m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropLast a) := by
  simpa only [corner, LinearMap.comp_apply, coefficientInclusion, coefficientProjection,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.inl_apply, LinearMap.snd_apply,
    NonUnital.face_last_tprod, leftAction, FirstOrder.lift_snd, map_zero, add_zero]

/-- Tensor distribution displays each actual coefficient face as its ordinary face and derivative corner. -/
theorem face_matrix (D : Derivation k A A) (n : ℕ) (i : Fin (n + 2)) :
    ((tensorIso k A M D n).hom.hom).comp
      (NonUnital.face (leftAction k A M D) (rightAction k A M) (actions_commute k A M D) n i).hom =
    (FirstOrder.lift
      (NonUnital.face (leftBase k A M) (rightBase k A M) (ordinary_actions_commute k A M) n i).hom
      (corner k A M D n i)).comp ((tensorIso k A M D (n + 1)).hom.hom) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  rcases m with ⟨x, y⟩
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun l => ?_) j) i
  · simp [tensorIso, TensorProduct.prodLeft_tmul, FirstOrder.lift, corner_castSucc,
      NonUnital.face_first_tprod, rightAction]
  · simp only [Fin.succ_last, LinearMap.comp_apply, NonUnital.face_last_tprod,
      tensorIso, TensorProduct.prodLeft_tmul, leftAction, FirstOrder.lift_fst,
      FirstOrder.lift_snd, corner_last_tprod, TensorProduct.add_tmul]
  · simp [tensorIso, TensorProduct.prodLeft_tmul, FirstOrder.lift,
      NonUnital.face_inner_tprod, corner_castSucc]

/-- The actual derivative corner sum is minus the signed contraction. -/
theorem corner_boundary (D : Derivation k A A) (n : ℕ) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • corner k A M D n i) =
      -(contraction k A M D n).hom := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, corner_castSucc, smul_zero, Finset.sum_const_zero, zero_add,
    Fin.val_last, contraction]
  rw [← Int.cast_smul_eq_zsmul k]
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ, mul_neg_one, neg_smul, neg_neg]

/-- The actual extension differential transported by tensor distribution. -/
def matrixBoundary (D : Derivation k A A) (n : ℕ) : W (n + 1) × W (n + 1) →ₗ[k] W n × W n :=
  ((tensorIso k A M D n).hom.hom).comp
    (((extensionComplex k A M D).d (n + 1) n).hom.comp
      ((tensorIso k A M D (n + 1)).inv.hom))

/-- The full native boundary matrix has the ordinary diagonal and minus contraction. -/
theorem matrixBoundary_eq (D : Derivation k A A) (n : ℕ) :
    matrixBoundary k A M D n =
      FirstOrder.lift ((baseComplex k A M).d (n + 1) n).hom (-(contraction k A M D n).hom) := by
  rw [matrixBoundary, NonUnital.complex_d]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.comp_sum, LinearMap.sum_comp,
    LinearMap.comp_smul, LinearMap.smul_comp]
  have hface (i : Fin (n + 2)) :
      (((tensorIso k A M D n).hom.hom).comp
        (NonUnital.face (leftAction k A M D) (rightAction k A M) (actions_commute k A M D) n i).hom).comp
        ((tensorIso k A M D (n + 1)).inv.hom) =
      FirstOrder.lift
        (NonUnital.face (leftBase k A M) (rightBase k A M) (ordinary_actions_commute k A M) n i).hom
        (corner k A M D n i) := by
    rw [face_matrix, LinearMap.comp_assoc]
    have hid := congrArg ModuleCat.Hom.hom (tensorIso k A M D (n + 1)).inv_hom_id
    rw [hid, LinearMap.comp_id]
  simp only [hface, ← FirstOrder.lift_zsmul]
  rw [← FirstOrder.lift_sum, corner_boundary]
  congr 1
  exact (congrArg ModuleCat.Hom.hom (NonUnital.complex_d
    (l := leftBase k A M) (r := rightBase k A M) (h := ordinary_actions_commute k A M) n)).symm

/-- The transported native extension boundary square is zero. -/
theorem matrixBoundary_square (D : Derivation k A A) (n : ℕ) :
    (matrixBoundary k A M D n).comp (matrixBoundary k A M D (n + 1)) = 0 := by
  apply LinearMap.ext
  intro x
  change (tensorIso k A M D n).hom
    (((extensionComplex k A M D).d (n + 1) n)
      ((tensorIso k A M D (n + 1)).inv
        ((tensorIso k A M D (n + 1)).hom
          (((extensionComplex k A M D).d (n + 2) (n + 1))
            ((tensorIso k A M D (n + 2)).inv x))))) = 0
  have hx := ConcreteCategory.congr_hom (tensorIso k A M D (n + 1)).hom_inv_id
    (((extensionComplex k A M D).d (n + 2) (n + 1))
      ((tensorIso k A M D (n + 2)).inv x))
  change (tensorIso k A M D (n + 1)).inv
    ((tensorIso k A M D (n + 1)).hom
      (((extensionComplex k A M D).d (n + 2) (n + 1))
        ((tensorIso k A M D (n + 2)).inv x))) = _ at hx
  rw [hx]
  have h := ConcreteCategory.congr_hom
    ((extensionComplex k A M D).d_comp_d (n + 2) (n + 1) n)
    ((tensorIso k A M D (n + 2)).inv x)
  simpa only [map_zero] using congrArg ((tensorIso k A M D n).hom) h

/-- All-degree contraction/b anticommutation is earned from the actual native coefficient extension. -/
theorem anticommutation (D : Derivation k A A) (n : ℕ) :
    (baseComplex k A M).d (n + 2) (n + 1) ≫ contraction k A M D n +
      contraction k A M D (n + 1) ≫ (baseComplex k A M).d (n + 1) n = 0 := by
  have h := matrixBoundary_square k A M D n
  rw [matrixBoundary_eq, matrixBoundary_eq, FirstOrder.lift_comp, ← FirstOrder.lift_zero] at h
  have hc := FirstOrder.coefficient_eq_of_lift_eq h
  simp only [LinearMap.neg_comp, LinearMap.comp_neg] at hc
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero]
  have hn := congrArg Neg.neg hc
  simpa only [neg_add, neg_neg, neg_zero] using hn

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientExtension
