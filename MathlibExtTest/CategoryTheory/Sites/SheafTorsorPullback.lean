/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorPullback

/-!
# Tests for the pullback of a torsor along a functor of sites
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorPullback

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe t w v u v' u'

section Comap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {R : Type w} [Ring R] {M : Sheaf J (ModuleCat.{w} R)}
  (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]

/-- The pullback acts through the action on `P`. -/
example (T : SheafTorsor M) (U : Dᵒᵖ) (p : T.P.obj.obj (F.op.obj U))
    (m : M.obj.obj (F.op.obj U)) :
    (T.comap (K := K) F).act U p m = T.act (F.op.obj U) p m :=
  rfl

/-- Pulling back along the identity functor gives back the same action. -/
example (T : SheafTorsor M) (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    (T.comap (K := J) (𝟭 C)).act U p m = T.act U p m :=
  rfl

end Comap

section Class

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
  {R : Type (max u v)} [Ring R] {M : Sheaf J (ModuleCat.{max u v} R)}
  (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
  [HasSheafify J (ModuleCat.{max u v} R)] [HasSheafify K (ModuleCat.{max u v} R)]
  [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]
  [K.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [K.PreservesSheafification (forget (ModuleCat.{max u v} R))]
  [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))] [HasExt.{t} (Sheaf K (ModuleCat.{max u v} R))]
  [(F.sheafPushforwardContinuous (ModuleCat.{max u v} R) K J).Additive]
  [PreservesFiniteLimits (F.sheafPushforwardContinuous (ModuleCat.{max u v} R) K J)]
  [PreservesFiniteColimits (F.sheafPushforwardContinuous (ModuleCat.{max u v} R) K J)]

/-- The class of the pullback is the image of the class, through the map from the constant
sheaf. -/
example (T : SheafTorsor M) :
    (T.comap (K := K) F).torsorClass.{t} =
      (Abelian.Ext.mk₀ (SheafTorsor.toPushforwardConstantSheaf F)).comp
        (Abelian.Ext.mapExactFunctor (F.sheafPushforwardContinuous _ K J) T.torsorClass.{t})
        (zero_add 1) :=
  SheafTorsor.torsorClass_comap F T

/-- Isomorphic torsors have pullbacks with the same class. -/
example {T T' : SheafTorsor M} (e : T ≅ T') :
    (T.comap (K := K) F).torsorClass.{t} = (T'.comap (K := K) F).torsorClass.{t} := by
  rw [SheafTorsor.torsorClass_comap, SheafTorsor.torsorClass_comap,
    SheafTorsor.torsorClass_eq_of_hom e.hom]

/-- Precomposed with the sheafification unit, the map `toPushforwardConstantSheaf` is the
restriction along `F` of the sheafification unit of the constant presheaf `R` on `C`. -/
example : toSheafify K ((Functor.const Dᵒᵖ).obj (ModuleCat.of R R)) ≫
      (SheafTorsor.toPushforwardConstantSheaf (K := K) (J := J) (R := R) F).hom =
    Functor.whiskerLeft F.op (toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))) :=
  ((sheafificationAdjunction K (ModuleCat.{max u v} R)).homEquiv_unit _ _
    (SheafTorsor.toPushforwardConstantSheaf (K := K) (J := J) (R := R) F)).symm.trans
      (Equiv.apply_symm_apply _ _)

end Class

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorPullback
