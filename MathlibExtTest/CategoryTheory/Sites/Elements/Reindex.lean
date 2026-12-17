/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.Elements.Reindex

/-!
# Clients of reindexing sheaves on sites of elements

The clients use an arbitrary site and maps of sheaves of types in an independent value universe.
They read the projections of points of pullbacks of sheaves, the first projection and the inverse
reconstruction of the fiber comparison, the identity law, the composition law for two successive
reindexings along arbitrary maps `b : E ⟶ D` and `a : D ⟶ A`, and the adjunction exhibiting
reindexing as a right adjoint.
-/

set_option autoImplicit false

open CategoryTheory Opposite Limits Functor.Elements

universe w v u

namespace ElementsReindexTests

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A D E : Sheaf J (Type w)} (a : D ⟶ A) (b : E ⟶ D)

section PullbackObj

variable {B : Sheaf J (Type w)} (f : B ⟶ A) (g : D ⟶ A) (Y : Cᵒᵖ)

-- Points of a pullback of sheaves are the pairs with equal images.
example (z : (pullback f g).obj.obj Y) :
    (Sheaf.pullbackObjEquiv f g Y z).1 =
      ((pullback.fst f g).hom.app Y z, (pullback.snd f g).hom.app Y z) :=
  let hc := isLimitOfHasPullbackOfPreservesLimit
    (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj Y) f g
  Prod.ext (PullbackCone.IsLimit.equivPullbackObj_apply_fst hc z)
    (PullbackCone.IsLimit.equivPullbackObj_apply_snd hc z)

example (x : Types.PullbackObj (f.hom.app Y) (g.hom.app Y)) :
    (pullback.fst f g).hom.app Y ((Sheaf.pullbackObjEquiv f g Y).symm x) = x.1.1 ∧
      (pullback.snd f g).hom.app Y ((Sheaf.pullbackObjEquiv f g Y).symm x) = x.1.2 :=
  ⟨Sheaf.fst_pullbackObjEquiv_symm_apply f g Y x, Sheaf.snd_pullbackObjEquiv_symm_apply f g Y x⟩

example {z z' : (pullback f g).obj.obj Y}
    (h₁ : (pullback.fst f g).hom.app Y z = (pullback.fst f g).hom.app Y z')
    (h₂ : (pullback.snd f g).hom.app Y z = (pullback.snd f g).hom.app Y z') : z = z' :=
  Sheaf.pullbackObj_ext f g Y h₁ h₂

end PullbackObj

-- The fiber comparison is the first projection; its inverse has projections `m` and `d`.
example (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (z : {z : (pullback M.hom a).obj.obj U.unop.obj //
      (pullback.snd M.hom a).hom.app U.unop.obj z = U.unop.val}) :
    (Sheaf.pullbackFiberEquiv a M U z).1 = (pullback.fst M.hom a).hom.app U.unop.obj z.1 :=
  Sheaf.pullbackFiberEquiv_apply_coe a M U z

example (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (m : {m : M.left.obj.obj U.unop.obj //
      M.hom.hom.app U.unop.obj m = a.hom.app U.unop.obj U.unop.val}) :
    (pullback.fst M.hom a).hom.app U.unop.obj ((Sheaf.pullbackFiberEquiv a M U).symm m).1 = m.1 ∧
      (pullback.snd M.hom a).hom.app U.unop.obj ((Sheaf.pullbackFiberEquiv a M U).symm m).1 =
        U.unop.val :=
  ⟨Sheaf.fst_pullbackFiberEquiv_symm_apply_coe a M U m,
    Sheaf.snd_pullbackFiberEquiv_symm_apply_coe a M U m⟩

-- The components of the natural isomorphism are the fiber comparisons, in both directions.
example (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (z : ((Sheaf.overEquivElements D).functor.obj ((Over.pullback a).obj M)).obj.obj (op U)) :
    (((Sheaf.overPullbackElementsIso a).hom.app M).hom.app (op U) z).1 =
      (pullback.fst M.hom a).hom.app U.unop.obj z.1 := by
  rw [Sheaf.overPullbackElementsIso_hom_app_hom_app]
  rfl

example (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (m : ((Sheaf.overEquivElements A).functor.obj M).obj.obj
      (op ((NatTrans.mapElements a.hom).op.obj U))) :
    (pullback.snd M.hom a).hom.app U.unop.obj
      (((Sheaf.overPullbackElementsIso a).inv.app M).hom.app (op U) m).1 = U.unop.val := by
  rw [Sheaf.overPullbackElementsIso_inv_app_hom_app]
  exact Sheaf.snd_pullbackFiberEquiv_symm_apply_coe a M U m

example (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (m : ((Sheaf.overEquivElements A).functor.obj M).obj.obj
      (op ((NatTrans.mapElements a.hom).op.obj U))) :
    (pullback.fst M.hom a).hom.app U.unop.obj
      (((Sheaf.overPullbackElementsIso a).inv.app M).hom.app (op U) m).1 = m.1 := by
  rw [Sheaf.overPullbackElementsIso_inv_app_hom_app]
  exact Sheaf.fst_pullbackFiberEquiv_symm_apply_coe a M U m

example (M : Over A) :
    (Sheaf.overPullbackElementsIso a).hom.app M ≫ (Sheaf.overPullbackElementsIso a).inv.app M =
      𝟙 _ :=
  (Sheaf.overPullbackElementsIso a).hom_inv_id_app M

-- The reindexed fiber sheaf of `M` along `a` has the fiber of `M` over `(X, a d)` at `(X, d)`.
example (M : Over A) (U : D.obj.Elementsᵒᵖ) :
    (((NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) (J.elements D.obj)
      (J.elements A.obj)).obj ((Sheaf.overEquivElements A).functor.obj M)).obj.obj (op U) =
      {m : M.left.obj.obj U.unop.obj //
        M.hom.hom.app U.unop.obj m = a.hom.app U.unop.obj U.unop.val} :=
  rfl

-- Identity and composition laws.
example (M : Over A) :
    (Sheaf.overPullbackElementsIso (𝟙 A)).hom.app M ≫
        (Functor.sheafPushforwardContinuousId (Type w) (J.elements A.obj)).hom.app
          ((Sheaf.overEquivElements A).functor.obj M) =
      (Sheaf.overEquivElements A).functor.map (Over.pullbackId.hom.app M) :=
  Sheaf.overPullbackElementsIso_id M

example (M : Over A) :
    (Sheaf.overEquivElements E).functor.map ((Over.pullbackComp b a).hom.app M) ≫
        (Sheaf.overPullbackElementsIso b).hom.app ((Over.pullback a).obj M) ≫
        ((NatTrans.mapElements b.hom).op.sheafPushforwardContinuous (Type w) (J.elements E.obj)
          (J.elements D.obj)).map ((Sheaf.overPullbackElementsIso a).hom.app M) ≫
        (Functor.sheafPushforwardContinuousComp (NatTrans.mapElements b.hom).op
          (NatTrans.mapElements a.hom).op (Type w) (J.elements E.obj) (J.elements D.obj)
          (J.elements A.obj)).hom.app ((Sheaf.overEquivElements A).functor.obj M) =
      (Sheaf.overPullbackElementsIso (b ≫ a)).hom.app M :=
  Sheaf.overPullbackElementsIso_comp b a M

-- Evaluated at a point, the composite comparison for `b ≫ a` is the first projection of the
-- pullback along `b ≫ a`.
example (M : Over A) (U : E.obj.Elementsᵒᵖ)
    (z : ((Sheaf.overEquivElements E).functor.obj ((Over.pullback (b ≫ a)).obj M)).obj.obj
      (op U)) :
    (((Sheaf.overPullbackElementsIso (b ≫ a)).hom.app M).hom.app (op U) z).1 =
      (pullback.fst M.hom (b ≫ a)).hom.app U.unop.obj z.1 :=
  rfl

-- Reindexing is a right adjoint, hence preserves all limits.
noncomputable example :
    (Sheaf.overEquivElements D).inverse ⋙ Over.map a ⋙ (Sheaf.overEquivElements A).functor ⊣
      (NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) (J.elements D.obj)
        (J.elements A.obj) :=
  Sheaf.elementsReindexAdjunction a

example : ((NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) (J.elements D.obj)
    (J.elements A.obj)).IsRightAdjoint :=
  inferInstance

example : PreservesFiniteLimits ((NatTrans.mapElements a.hom).op.sheafPushforwardContinuous
    (Type w) (J.elements D.obj) (J.elements A.obj)) :=
  inferInstance

-- Restriction along the projection of the site of elements is a right adjoint, with the total
-- sheaf as left adjoint and the literal correspondence of morphisms.
example : (Sheaf.overEquivElements A).inverse ⋙ Over.forget A ⊣
    (π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J :=
  Sheaf.elementsRestrictionAdjunction A

example (F : Sheaf (J.elements A.obj) (Type w)) (S : Sheaf J (Type w))
    (φ : ((Sheaf.overEquivElements A).inverse ⋙ Over.forget A).obj F ⟶ S) (U : A.obj.Elementsᵒᵖ)
    (s : F.obj.obj (op U)) :
    ((Sheaf.elementsRestrictionAdjunction A).homEquiv F S φ).hom.app (op U) s =
      φ.hom.app U.unop.obj ⟨U.unop.val, s⟩ :=
  Sheaf.elementsRestrictionAdjunction_homEquiv_apply_hom_app A F S φ U s

example (F : Sheaf (J.elements A.obj) (Type w)) (S : Sheaf J (Type w))
    (ψ : F ⟶ ((π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J).obj S)
    (X : Cᵒᵖ) (x : A.obj.obj X) (s : F.obj.obj (op (op (A.obj.elementsMk X x)))) :
    (((Sheaf.elementsRestrictionAdjunction A).homEquiv F S).symm ψ).hom.app X ⟨x, s⟩ =
      ψ.hom.app (op (op (A.obj.elementsMk X x))) s :=
  Sheaf.elementsRestrictionAdjunction_homEquiv_symm_apply_hom_app A F S ψ X x s

example : PreservesFiniteLimits
    ((π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J) :=
  inferInstance

-- By uniqueness of right adjoints, the restriction is the fiber sheaf of the projections
-- `A ⨯ S ⟶ A`, the image of `Over.star A`.
noncomputable example : Over.star A ⋙ (Sheaf.overEquivElements A).functor ≅
    (π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J :=
  ((Sheaf.overEquivElements A).symm.toAdjunction.comp (Over.forgetAdjStar A)).rightAdjointUniq
    (Sheaf.elementsRestrictionAdjunction A)

end ElementsReindexTests
