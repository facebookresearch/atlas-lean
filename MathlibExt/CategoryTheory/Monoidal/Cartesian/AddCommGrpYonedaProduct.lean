/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.AddCommGrpYoneda
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Binary products of additive Yoneda presheaves

Suppose a chosen binary product of two internal commutative additive groups has an internal
commutative additive group structure for which its two projections are additive. The additive
Yoneda presheaf of the product is the product of the two additive Yoneda presheaves. At each
stage, the comparison takes the two composites with the projections, and its inverse is the
chosen pair lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits
open scoped CategoryTheory.AddMonObj

namespace CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {P A B : C} [AddGrpObj P] [IsCommAddMonObj P] [AddGrpObj A] [IsCommAddMonObj A]
  [AddGrpObj B] [IsCommAddMonObj B]

/-- Postcomposition by an additive morphism of the representing objects, at each stage. -/
def yonedaAddCommGrpObjPostcomp {X Y : C} [AddGrpObj X] [IsCommAddMonObj X]
    [AddGrpObj Y] [IsCommAddMonObj Y] (f : X ⟶ Y) [IsAddMonHom f] :
    yonedaAddCommGrpObj X ⟶ yonedaAddCommGrpObj Y where
  app T := AddCommGrpCat.ofHom
    { toFun := fun x : T.unop ⟶ X ↦ x ≫ f
      map_zero' := AddMonObj.zero_comp f
      map_add' x y := AddMonObj.add_comp x y f }
  naturality _ _ g := AddCommGrpCat.ext fun x ↦ Category.assoc g.unop x f

/-- At each stage, postcomposition is ordinary composition with the representing morphism. -/
@[simp] theorem yonedaAddCommGrpObjPostcomp_app_apply {X Y : C} [AddGrpObj X] [IsCommAddMonObj X]
    [AddGrpObj Y] [IsCommAddMonObj Y] (f : X ⟶ Y) [IsAddMonHom f]
    (T : Cᵒᵖ) (x : T.unop ⟶ X) : (yonedaAddCommGrpObjPostcomp f).app T x = x ≫ f := rfl

variable (left : P ⟶ A) (right : P ⟶ B) [IsAddMonHom left] [IsAddMonHom right]
  (h : IsLimit (BinaryFan.mk left right))

/-- For a chosen binary product with additive projections, the two induced projections
of additive Yoneda presheaves exhibit a binary product in the presheaf category. -/
def yonedaAddCommGrpObjProductIsLimit (h : IsLimit (BinaryFan.mk left right)) : IsLimit
    (BinaryFan.mk (yonedaAddCommGrpObjPostcomp left) (yonedaAddCommGrpObjPostcomp right)) := by
  apply evaluationJointlyReflectsLimits
  intro T
  refine (isLimitMapConeBinaryFanEquiv ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj T) _ _).symm ?_
  let e : (T.unop ⟶ P) ≃+ (T.unop ⟶ A) × (T.unop ⟶ B) :=
    { toFun z := (z ≫ left, z ≫ right)
      invFun xy := h.lift (BinaryFan.mk xy.1 xy.2)
      left_inv _ := BinaryFan.IsLimit.hom_ext h
        (h.fac _ (.mk .left)) (h.fac _ (.mk .right))
      right_inv _ := Prod.ext (h.fac _ (.mk .left)) (h.fac _ (.mk .right))
      map_add' x y := Prod.ext (AddMonObj.add_comp x y left) (AddMonObj.add_comp x y right) }
  refine BinaryFan.IsLimit.mk _
    (fun f g ↦ AddCommGrpCat.ofHom (e.symm.toAddMonoidHom.comp (f.hom.prod g.hom))) ?_ ?_ ?_
  · intro Q f g
    apply AddCommGrpCat.ext
    intro z
    change (e (e.symm (f z, g z))).1 = f z
    exact congrArg _root_.Prod.fst (e.apply_symm_apply (f z, g z))
  · intro Q f g
    apply AddCommGrpCat.ext
    intro z
    change (e (e.symm (f z, g z))).2 = g z
    exact congrArg _root_.Prod.snd (e.apply_symm_apply (f z, g z))
  · intro Q f g k hf hg
    apply AddCommGrpCat.ext
    intro z
    apply e.injective
    exact (Prod.ext (congrArg (fun f : Q ⟶ _ ↦ f z) hf)
      (congrArg (fun g : Q ⟶ _ ↦ g z) hg)).trans (e.apply_symm_apply (f z, g z)).symm

/-- The additive Yoneda presheaf of the chosen product is naturally isomorphic to the
categorical product of the two additive Yoneda presheaves. -/
def yonedaAddCommGrpObjProductIso (h : IsLimit (BinaryFan.mk left right)) :
    yonedaAddCommGrpObj P ≅ yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B :=
  (yonedaAddCommGrpObjProductIsLimit left right h).conePointUniqueUpToIso (limit.isLimit (pair _ _))

/-- The two projections of the forward comparison at a stage are postcomposition with the
two chosen product projections. -/
theorem yonedaAddCommGrpObjProductIso_hom_app (T : Cᵒᵖ) (z : T.unop ⟶ P) :
    (prod.fst : yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B ⟶ _).app T
      ((yonedaAddCommGrpObjProductIso left right h).hom.app T z) = z ≫ left ∧
    (prod.snd : yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B ⟶ _).app T
      ((yonedaAddCommGrpObjProductIso left right h).hom.app T z) = z ≫ right := by
  let hi := yonedaAddCommGrpObjProductIsLimit left right h
  let hk := limit.isLimit (pair (yonedaAddCommGrpObj A) (yonedaAddCommGrpObj B))
  constructor
  · exact congrArg (fun f : yonedaAddCommGrpObj P ⟶ yonedaAddCommGrpObj A ↦ f.app T z)
      (hi.conePointUniqueUpToIso_hom_comp hk (.mk .left))
  · exact congrArg (fun f : yonedaAddCommGrpObj P ⟶ yonedaAddCommGrpObj B ↦ f.app T z)
      (hi.conePointUniqueUpToIso_hom_comp hk (.mk .right))

/-- The inverse comparison at a stage is the chosen pair lift of the two projections of
its input. -/
theorem yonedaAddCommGrpObjProductIso_inv_app (T : Cᵒᵖ)
    (z : (yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B).obj T) :
    (yonedaAddCommGrpObjProductIso left right h).inv.app T z = h.lift (BinaryFan.mk
      ((prod.fst : yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B ⟶ _).app T z)
      ((prod.snd : yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B ⟶ _).app T z)) := by
  let hi := yonedaAddCommGrpObjProductIsLimit left right h
  let hk := limit.isLimit (pair (yonedaAddCommGrpObj A) (yonedaAddCommGrpObj B))
  let pairLift := BinaryFan.mk
    ((prod.fst : yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B ⟶ _).app T z)
    ((prod.snd : yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B ⟶ _).app T z)
  apply BinaryFan.IsLimit.hom_ext h
  · exact (congrArg (fun f : (yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B) ⟶
        yonedaAddCommGrpObj A ↦ f.app T z)
      (hi.conePointUniqueUpToIso_inv_comp hk (.mk .left))).trans (h.fac pairLift (.mk .left)).symm
  · exact (congrArg (fun f : (yonedaAddCommGrpObj A ⨯ yonedaAddCommGrpObj B) ⟶
        yonedaAddCommGrpObj B ↦ f.app T z)
      (hi.conePointUniqueUpToIso_inv_comp hk (.mk .right))).trans (h.fac pairLift (.mk .right)).symm

end CategoryTheory
