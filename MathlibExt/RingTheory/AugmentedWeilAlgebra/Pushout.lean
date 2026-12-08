/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Pushouts of augmented Weil maps

The tensor coproduct over the field is quotiented by the relations identifying
the two images of the common source. These relations lie in the augmentation
ideal, and the induced augmentation ideal is the image of the original one.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AugmentedWeilAlgebra

universe u v w

variable {𝕜 : Type v} [Field 𝕜] {A B C : AugmentedWeilAlgebra.{u} 𝕜}

local notation "T" => tensorProduct 𝕜 B C
local notation "ιL" => tensorProductIncludeLeft 𝕜 B C
local notation "ιR" => tensorProductIncludeRight 𝕜 B C
private abbrev carrierAlg {X Y : AugmentedWeilAlgebra.{u} 𝕜} (m : X ⟶ Y) :
    X.carrier →ₐ[𝕜] Y.carrier := (forgetToCommAlgCat.map m).hom

/-- The two images of each element of the common source are identified in the tensor algebra. -/
def pushoutRelations (f : A ⟶ B) (g : A ⟶ C) : Ideal (T).carrier :=
  Ideal.span (Set.range fun a : A.carrier ↦ (carrierAlg (f ≫ ιL)) a - (carrierAlg (g ≫ ιR)) a)

private abbrev quotient (f : A ⟶ B) (g : A ⟶ C) :=
  Ideal.Quotient.mkₐ 𝕜 (pushoutRelations f g)

private theorem relations_le_ker (f : A ⟶ B) (g : A ⟶ C) :
    pushoutRelations f g ≤ RingHom.ker (T).augmentation := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a, rfl⟩
  apply RingHom.mem_ker.mpr
  change (T).augmentation ((carrierAlg (f ≫ ιL)) a -
    (carrierAlg (g ≫ ιR)) a) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr ((DFunLike.congr_fun (augmentation_comm (f ≫ ιL)) a).trans
    (DFunLike.congr_fun (augmentation_comm (g ≫ ιR)) a).symm)

private def quotientAugmentation (f : A ⟶ B) (g : A ⟶ C) :=
  Ideal.Quotient.liftₐ (pushoutRelations f g) (T).augmentation
    (fun _ ha ↦ RingHom.mem_ker.mp (relations_le_ker f g ha))

private theorem quotientAugmentation_comp (f : A ⟶ B) (g : A ⟶ C) :
    (quotientAugmentation f g).comp (quotient f g) = (T).augmentation :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- The pushout carrier is the quotient of the tensor coproduct identifying the
common source; its order bound is the order bound of that tensor coproduct. -/
def pushoutWeil (f : A ⟶ B) (g : A ⟶ C) : AugmentedWeilAlgebra.{u} 𝕜 where
  carrier := CommAlgCat.of 𝕜 ((T).carrier ⧸ pushoutRelations f g)
  augmentation := quotientAugmentation f g
  moduleFinite := FiniteDimensional.of_surjective (quotient f g).toLinearMap
    (Ideal.Quotient.mkₐ_surjective 𝕜 (pushoutRelations f g))
  order := (T).order
  augmentationKernel_pow_succ := by
    let q := (quotient f g).toRingHom
    have hcomp : (quotientAugmentation f g).toRingHom.comp q = (T).augmentation.toRingHom :=
      congrArg AlgHom.toRingHom (quotientAugmentation_comp f g)
    have hcomap : Ideal.comap q (RingHom.ker (quotientAugmentation f g).toRingHom) =
        RingHom.ker (T).augmentation.toRingHom :=
      (RingHom.comap_ker (quotientAugmentation f g).toRingHom q).trans
        (congrArg RingHom.ker hcomp)
    have hker : Ideal.map q (RingHom.ker (T).augmentation.toRingHom) =
        RingHom.ker (quotientAugmentation f g).toRingHom :=
      (congrArg (Ideal.map q) hcomap).symm.trans
        (Ideal.map_comap_of_surjective q
          (Ideal.Quotient.mkₐ_surjective 𝕜 (pushoutRelations f g)) _)
    change RingHom.ker (quotientAugmentation f g).toRingHom ^ ((T).order + 1) = ⊥
    have vanish : RingHom.ker (T).augmentation.toRingHom ^ ((T).order + 1) = ⊥ :=
      (T).augmentationKernel_pow_succ
    rw [← hker, ← Ideal.map_pow, vanish, Ideal.map_bot]

/-- The left leg is the original left tensor inclusion followed by the quotient. -/
def pushoutWeilInl (f : A ⟶ B) (g : A ⟶ C) : B ⟶ pushoutWeil f g :=
  homMk ((quotient f g).comp (carrierAlg (ιL)))
    ((AlgHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun h : (T).carrier →ₐ[𝕜] 𝕜 ↦ h.comp (carrierAlg ιL))
        (quotientAugmentation_comp f g)).trans
        (augmentation_comm ιL)))

/-- The right leg is the original right tensor inclusion followed by the quotient. -/
def pushoutWeilInr (f : A ⟶ B) (g : A ⟶ C) : C ⟶ pushoutWeil f g :=
  homMk ((quotient f g).comp (carrierAlg (ιR)))
    ((AlgHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun h : (T).carrier →ₐ[𝕜] 𝕜 ↦ h.comp (carrierAlg ιR))
        (quotientAugmentation_comp f g)).trans
        (augmentation_comm ιR)))

private theorem condition (f : A ⟶ B) (g : A ⟶ C) :
    f ≫ pushoutWeilInl f g = g ≫ pushoutWeilInr f g := by
  apply AugmentedWeilAlgebra.hom_ext
  apply AlgHom.ext
  intro a
  change quotient f g ((carrierAlg (f ≫ ιL)) a) = quotient f g ((carrierAlg (g ≫ ιR)) a)
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a, rfl⟩)

/-- The augmented Weil pushout cocone with its original tensor-quotient legs. -/
def pushoutWeilCocone (f : A ⟶ B) (g : A ⟶ C) : PushoutCocone f g :=
  PushoutCocone.mk (pushoutWeilInl f g) (pushoutWeilInr f g) (condition f g)

private def tensorMediator {Z : Type w} [CommRing Z] [Algebra 𝕜 Z]
    (l : B.carrier →ₐ[𝕜] Z) (r : C.carrier →ₐ[𝕜] Z) :
    (T).carrier →ₐ[𝕜] Z := Algebra.TensorProduct.lift l r (fun _ _ ↦ Commute.all _ _)

private theorem tensorMediator_left {Z : Type w} [CommRing Z] [Algebra 𝕜 Z] (l : B.carrier →ₐ[𝕜] Z)
    (r : C.carrier →ₐ[𝕜] Z) : (tensorMediator l r).comp (carrierAlg (ιL)) = l := by
  apply AlgHom.ext
  intro x
  change Algebra.TensorProduct.lift l r (fun _ _ ↦ Commute.all _ _) (x ⊗ₜ[𝕜] 1) = l x
  exact (Algebra.TensorProduct.lift_tmul l r (fun _ _ ↦ Commute.all _ _) x 1).trans
    ((congrArg (fun a : Z ↦ l x * a) (map_one r)).trans (mul_one _))

private theorem tensorMediator_right {Z : Type w} [CommRing Z] [Algebra 𝕜 Z] (l : B.carrier →ₐ[𝕜] Z)
    (r : C.carrier →ₐ[𝕜] Z) : (tensorMediator l r).comp (carrierAlg (ιR)) = r := by
  apply AlgHom.ext
  intro y
  change Algebra.TensorProduct.lift l r (fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[𝕜] y) = r y
  exact (Algebra.TensorProduct.lift_tmul l r (fun _ _ ↦ Commute.all _ _) 1 y).trans
    ((congrArg (fun a : Z ↦ a * r y) (map_one l)).trans (one_mul _))

private def quotientMediator {Z : Type w} [CommRing Z] [Algebra 𝕜 Z] (f : A ⟶ B) (g : A ⟶ C)
    (l : B.carrier →ₐ[𝕜] Z) (r : C.carrier →ₐ[𝕜] Z)
    (h : l.comp (carrierAlg f) = r.comp (carrierAlg g)) : (pushoutWeil f g).carrier →ₐ[𝕜] Z :=
  Ideal.Quotient.liftₐ (pushoutRelations f g) (tensorMediator l r) fun t ht ↦ by
    have hker : pushoutRelations f g ≤ RingHom.ker (tensorMediator l r) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      apply RingHom.mem_ker.mpr
      change tensorMediator l r ((carrierAlg (f ≫ ιL)) a - (carrierAlg (g ≫ ιR)) a) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((DFunLike.congr_fun (tensorMediator_left l r) (carrierAlg f a)).trans
        ((DFunLike.congr_fun h a).trans
          (DFunLike.congr_fun (tensorMediator_right l r) (carrierAlg g a)).symm))
    exact RingHom.mem_ker.mp (hker ht)

private theorem quotientMediator_left {Z : Type w} [CommRing Z] [Algebra 𝕜 Z]
    (f : A ⟶ B) (g : A ⟶ C) (l : B.carrier →ₐ[𝕜] Z) (r : C.carrier →ₐ[𝕜] Z)
    (h : l.comp (carrierAlg f) = r.comp (carrierAlg g)) :
    (quotientMediator f g l r h).comp (carrierAlg (pushoutWeilInl f g)) = l := by
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun (tensorMediator_left l r) x

private theorem quotientMediator_right {Z : Type w} [CommRing Z] [Algebra 𝕜 Z]
    (f : A ⟶ B) (g : A ⟶ C) (l : B.carrier →ₐ[𝕜] Z) (r : C.carrier →ₐ[𝕜] Z)
    (h : l.comp (carrierAlg f) = r.comp (carrierAlg g)) :
    (quotientMediator f g l r h).comp (carrierAlg (pushoutWeilInr f g)) = r := by
  apply AlgHom.ext
  intro y
  exact DFunLike.congr_fun (tensorMediator_right l r) y

private theorem quotient_hom_ext {Z : Type w} [CommRing Z] [Algebra 𝕜 Z] (f : A ⟶ B) (g : A ⟶ C)
    {l r : (pushoutWeil f g).carrier →ₐ[𝕜] Z}
    (hl : l.comp (carrierAlg (pushoutWeilInl f g)) = r.comp (carrierAlg (pushoutWeilInl f g)))
    (hr : l.comp (carrierAlg (pushoutWeilInr f g)) = r.comp (carrierAlg (pushoutWeilInr f g))) :
    l = r := by
  have h : l.comp (quotient f g) = r.comp (quotient f g) :=
    Algebra.TensorProduct.ext hl hr
  apply AlgHom.ext
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective 𝕜 (pushoutRelations f g) a
  exact DFunLike.congr_fun h a

/-- The original tensor-quotient cocone also gives the pushout in ordinary algebras. -/
def forgetToCommAlgCat_pushoutWeilIsColimit (f : A ⟶ B) (g : A ⟶ C) :
    IsColimit (PushoutCocone.mk (forgetToCommAlgCat.map (pushoutWeilInl f g))
      (forgetToCommAlgCat.map (pushoutWeilInr f g)) (by
        simp only [← forgetToCommAlgCat.map_comp]
        exact congrArg (fun m : A ⟶ pushoutWeil f g ↦ forgetToCommAlgCat.map m) (condition f g)) :
      PushoutCocone (forgetToCommAlgCat.map f) (forgetToCommAlgCat.map g)) := by
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ CommAlgCat.ofHom (quotientMediator f g s.inl.hom s.inr.hom
      (congrArg CommAlgCat.Hom.hom s.condition))) ?_ ?_ ?_
  · intro s
    exact CommAlgCat.hom_ext (quotientMediator_left f g _ _
      (congrArg CommAlgCat.Hom.hom s.condition))
  · intro s
    exact CommAlgCat.hom_ext (quotientMediator_right f g _ _
      (congrArg CommAlgCat.Hom.hom s.condition))
  · intro s m hl hr
    apply CommAlgCat.hom_ext
    have he := congrArg CommAlgCat.Hom.hom s.condition
    refine quotient_hom_ext f g ?_ ?_
    · exact (congrArg CommAlgCat.Hom.hom hl).trans (quotientMediator_left f g _ _ he).symm
    · exact (congrArg CommAlgCat.Hom.hom hr).trans (quotientMediator_right f g _ _ he).symm

/-- The tensor quotient is the pushout of the original augmented Weil maps. -/
def pushoutWeilIsColimit (f : A ⟶ B) (g : A ⟶ C) : IsColimit (pushoutWeilCocone f g) := by
  let agree (s : PushoutCocone f g) :
      (carrierAlg s.inl).comp (carrierAlg f) = (carrierAlg s.inr).comp (carrierAlg g) :=
    congrArg (fun h : A ⟶ s.pt ↦ carrierAlg h) s.condition
  let medi (s : PushoutCocone f g) :=
    quotientMediator f g (carrierAlg s.inl) (carrierAlg s.inr) (agree s)
  have mediLeft (s : PushoutCocone f g) :
      (medi s).comp (carrierAlg (pushoutWeilInl f g)) = carrierAlg s.inl :=
    quotientMediator_left f g _ _ (agree s)
  have mediRight (s : PushoutCocone f g) :
      (medi s).comp (carrierAlg (pushoutWeilInr f g)) = carrierAlg s.inr :=
    quotientMediator_right f g _ _ (agree s)
  have aug (s : PushoutCocone f g) : s.pt.augmentation.comp (medi s) =
      (pushoutWeil f g).augmentation := by
    apply quotient_hom_ext f g
    · rw [AlgHom.comp_assoc, mediLeft]
      exact (augmentation_comm s.inl).trans (augmentation_comm (pushoutWeilInl f g)).symm
    · rw [AlgHom.comp_assoc, mediRight]
      exact (augmentation_comm s.inr).trans (augmentation_comm (pushoutWeilInr f g)).symm
  refine PushoutCocone.IsColimit.mk _ (fun s ↦ homMk (medi s) (aug s)) ?_ ?_ ?_
  · intro s
    exact AugmentedWeilAlgebra.hom_ext (mediLeft s)
  · intro s
    exact AugmentedWeilAlgebra.hom_ext (mediRight s)
  · intro s m hl hr
    apply AugmentedWeilAlgebra.hom_ext
    refine quotient_hom_ext f g ?_ ?_
    · exact (congrArg (fun h : B ⟶ s.pt ↦ carrierAlg h) hl).trans (mediLeft s).symm
    · exact (congrArg (fun h : C ⟶ s.pt ↦ carrierAlg h) hr).trans (mediRight s).symm

/-- Forgetting augmentation preserves the pushout of the given span of augmented Weil maps. -/
theorem forgetToCommAlgCat_preservesPushout (f : A ⟶ B) (g : A ⟶ C) :
    PreservesColimit (span f g) forgetToCommAlgCat :=
  preservesColimit_of_preserves_colimit_cocone (pushoutWeilIsColimit f g)
    ((isColimitMapCoconePushoutCoconeEquiv forgetToCommAlgCat (condition f g)).symm
      (forgetToCommAlgCat_pushoutWeilIsColimit f g))

end AugmentedWeilAlgebra
