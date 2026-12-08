/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.AugmentedWeilAlgebra.Pushout
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.Pushout

/-!
# The relative tensor presentation of the Weil pushout

The quotient of the tensor coproduct over the field is also the tensor product
balanced over the common source. The scalars on the two factors come from the
given span maps, not their augmentations.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AugmentedWeilAlgebra

universe u v

variable {𝕜 : Type v} [Field 𝕜] {A B C : AugmentedWeilAlgebra.{u} 𝕜}

local notation "aHom" => CommAlgCat.Hom.hom
local notation "forgetMap" => forgetToCommAlgCat.map

/-- Compare the original Weil pushout with the ordinary tensor product over the common
source. On the quotient of a pure tensor over the field, the map returns the same pure
tensor over the common source. -/
def pushoutWeilTensorEquiv (f : A ⟶ B) (g : A ⟶ C) :
    letI : Algebra A.carrier B.carrier := (aHom (forgetMap f)).toRingHom.toAlgebra
    letI : Algebra A.carrier C.carrier := (aHom (forgetMap g)).toRingHom.toAlgebra
    (pushoutWeil f g).carrier ≃ₐ[𝕜] (B.carrier ⊗[A.carrier] C.carrier) := by
  let fA : A.carrier →ₐ[𝕜] B.carrier := aHom (forgetMap f)
  let gA : A.carrier →ₐ[𝕜] C.carrier := aHom (forgetMap g)
  letI := fA.toRingHom.toAlgebra
  letI := gA.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom fA
  letI := IsScalarTower.of_algHom gA
  let U := B.carrier ⊗[A.carrier] C.carrier
  let i : B.carrier →ₐ[𝕜] U := Algebra.TensorProduct.includeLeft
  let j : C.carrier →ₐ[𝕜] U :=
    (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] U).restrictScalars 𝕜
  have balanced (a : A.carrier) : i (fA a) = j (gA a) := by
    change fA a ⊗ₜ[A.carrier] (1 : C.carrier) = (1 : B.carrier) ⊗ₜ[A.carrier] gA a
    exact (Algebra.TensorProduct.algebraMap_apply (S := A.carrier) a).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' a)
  have agree : i.comp fA = j.comp gA := AlgHom.ext balanced
  let forward := quotientMediator f g i j agree
  let left : B.carrier →ₐ[𝕜] (pushoutWeil f g).carrier := aHom (forgetMap (pushoutWeilInl f g))
  let right : C.carrier →ₐ[𝕜] (pushoutWeil f g).carrier := aHom (forgetMap (pushoutWeilInr f g))
  let base := left.comp fA
  letI := base.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom base
  let l : B.carrier →ₐ[A.carrier] (pushoutWeil f g).carrier :=
    { left.toRingHom with commutes' := fun _ ↦ rfl }
  let r : C.carrier →ₐ[A.carrier] (pushoutWeil f g).carrier :=
    { right.toRingHom with commutes' := fun a ↦
        (DFunLike.congr_fun (congrArg (fun h : A ⟶ pushoutWeil f g ↦ aHom (forgetMap h))
          (pushoutWeilCocone f g).condition) a).symm }
  let back : U →ₐ[𝕜] (pushoutWeil f g).carrier :=
    (Algebra.TensorProduct.lift l r (fun _ _ ↦ Commute.all _ _)).restrictScalars 𝕜
  have forwardLeft : forward.comp left = i := quotientMediator_left f g i j agree
  have forwardRight : forward.comp right = j := quotientMediator_right f g i j agree
  have backTensor (x : B.carrier) (y : C.carrier) :
      back (x ⊗ₜ[A.carrier] y) = left x * right y :=
    Algebra.TensorProduct.lift_tmul l r (fun _ _ ↦ Commute.all _ _) x y
  have backLeft (x : B.carrier) : back (i x) = left x :=
    (backTensor x 1).trans ((congrArg (left x * ·) (map_one right)).trans (mul_one _))
  have backRight (y : C.carrier) : back (j y) = right y :=
    (backTensor 1 y).trans ((congrArg (· * right y) (map_one left)).trans (one_mul _))
  refine AlgEquiv.ofAlgHom (R := 𝕜) (A₂ := U) forward back ?_ ?_
  · apply AlgHom.ext
    intro t
    change forward (back t) = t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine (congrArg forward (backTensor x y)).trans ((map_mul forward _ _).trans ?_)
      have h := congrArg₂ (· * ·) (DFunLike.congr_fun forwardLeft x)
        (DFunLike.congr_fun forwardRight y)
      refine h.trans ?_
      change (x ⊗ₜ[A.carrier] (1 : C.carrier)) * ((1 : B.carrier) ⊗ₜ[A.carrier] y) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add back, map_add forward, hx, hy]
  · apply quotient_hom_ext f g
    · apply AlgHom.ext
      intro x
      change back (forward (left x)) = left x
      exact (congrArg back (DFunLike.congr_fun forwardLeft x)).trans (backLeft x)
    · apply AlgHom.ext
      intro y
      change back (forward (right y)) = right y
      exact (congrArg back (DFunLike.congr_fun forwardRight y)).trans (backRight y)

/-- The comparison sends each original pushout inclusion to the corresponding pure-tensor
inclusion over the common source. -/
theorem pushoutWeilTensorEquiv_inclusions (f : A ⟶ B) (g : A ⟶ C) :
    letI : Algebra A.carrier B.carrier := (aHom (forgetMap f)).toRingHom.toAlgebra
    letI : Algebra A.carrier C.carrier := (aHom (forgetMap g)).toRingHom.toAlgebra
    (∀ x : B.carrier, pushoutWeilTensorEquiv f g (aHom (forgetMap (pushoutWeilInl f g)) x) =
      x ⊗ₜ[A.carrier] (1 : C.carrier)) ∧
    (∀ y : C.carrier, pushoutWeilTensorEquiv f g (aHom (forgetMap (pushoutWeilInr f g)) y) =
      (1 : B.carrier) ⊗ₜ[A.carrier] y) := by
  let fA : A.carrier →ₐ[𝕜] B.carrier := aHom (forgetMap f)
  let gA : A.carrier →ₐ[𝕜] C.carrier := aHom (forgetMap g)
  let := fA.toRingHom.toAlgebra
  let := gA.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom fA
  let := IsScalarTower.of_algHom gA
  let U := B.carrier ⊗[A.carrier] C.carrier
  let i : B.carrier →ₐ[𝕜] U := Algebra.TensorProduct.includeLeft
  let j : C.carrier →ₐ[𝕜] U :=
    (Algebra.TensorProduct.includeRight : C.carrier →ₐ[A.carrier] U).restrictScalars 𝕜
  have agree : i.comp fA = j.comp gA := by
    apply AlgHom.ext
    intro a
    change fA a ⊗ₜ[A.carrier] (1 : C.carrier) = (1 : B.carrier) ⊗ₜ[A.carrier] gA a
    exact (Algebra.TensorProduct.algebraMap_apply (S := A.carrier) a).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' a)
  exact ⟨DFunLike.congr_fun (quotientMediator_left f g i j agree),
    DFunLike.congr_fun (quotientMediator_right f g i j agree)⟩

end AugmentedWeilAlgebra
