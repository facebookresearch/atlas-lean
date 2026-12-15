/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientInterchange
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientExtNaturality

/-!
# Actual horizontal coefficient squares on native Ext

The actual successively mapped resolution maps have the original native
horizontal coefficient component as their augmented base. Native Ext
naturality and exact-functor composition identify their action with the
iterated transported Ext class and its original coefficient map. Native
interchange and complex-composition comparison retain the same action in
either order and in the direct composite model. The native identity
comparison retains the corresponding original vertical coefficient action.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' w'' u v u' v' u'' v''

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable [HasExt.{w} C] [HasExt.{w'} D] [HasExt.{w''} E]
variable {F F' : C ⥤ D} {G G' : D ⥤ E}
variable [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
variable [F.PreservesProjectiveObjects] [F'.PreservesProjectiveObjects]
variable [G.PreservesProjectiveObjects] [G'.PreservesProjectiveObjects]
variable [F.PreservesHomology] [F'.PreservesHomology]
variable [G.PreservesHomology] [G'.PreservesHomology]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
variable {X Y : C} (P : ProjectiveResolution X)

/-- The actual horizontal original cochain map earns the iterated native Ext coefficient square. -/
theorem horizontalNatTrans_chainExtAction (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (G.mapProjectiveResolution (F.mapProjectiveResolution P))
        (G'.mapProjectiveResolution (F'.mapProjectiveResolution P))
        (NatTrans.mapProjectiveResolutionHorizontal P α β).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  rw [chainExtAction_of_hom]
  simpa only [Ext.comp_mapExactFunctor] using
    (Ext.mapExactFunctor_comp_mk₀_natTransApp ξ (α ◫ β)).symm

/-- Actual native interchange gives the same original Ext square in the other coefficient order. -/
theorem horizontalNatTrans_chainExtAction_interchange (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (G.mapProjectiveResolution (F.mapProjectiveResolution P))
        (G'.mapProjectiveResolution (F'.mapProjectiveResolution P))
        ((G.mapProjectiveResolutionHom (NatTrans.mapProjectiveResolution P α)).hom ≫
          (NatTrans.mapProjectiveResolution (F'.mapProjectiveResolution P) β).hom)
        (G'.obj (F'.obj Y)) n ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  rw [NatTrans.mapProjectiveResolution_interchange]
  exact horizontalNatTrans_chainExtAction P α β n ξ

/-- Direct native composite transport gives the same actual horizontal Ext coefficient square. -/
theorem horizontalNatTrans_chainExtAction_direct (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction ((F ⋙ G).mapProjectiveResolution P) ((F' ⋙ G').mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P (α ◫ β)).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  simpa only [Ext.comp_mapExactFunctor] using coefficientNatTrans_chainExtAction P
    (α ◫ β) n ξ

/-- The actual double and direct composite models have the same original native Ext action. -/
theorem horizontalNatTrans_chainExtAction_modelComparison (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (G.mapProjectiveResolution (F.mapProjectiveResolution P))
        (G'.mapProjectiveResolution (F'.mapProjectiveResolution P))
        (NatTrans.mapProjectiveResolutionHorizontal P α β).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      chainExtAction ((F ⋙ G).mapProjectiveResolution P) ((F' ⋙ G').mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P (α ◫ β)).hom (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') :=
  (horizontalNatTrans_chainExtAction P α β n ξ).trans
    (horizontalNatTrans_chainExtAction_direct P α β n ξ).symm

/-- The computed native comparison transports the actual horizontal cochain map itself. -/
theorem horizontalNatTrans_conjugate (α : F ⟶ F') (β : G ⟶ G') :
    (F.mapProjectiveResolutionCompIso G P).inv ≫
        (NatTrans.mapProjectiveResolutionHorizontal P α β).hom ≫
        (F'.mapProjectiveResolutionCompIso G' P).hom =
      (NatTrans.mapProjectiveResolution P (α ◫ β)).hom := by
  rw [← Category.assoc, NatTrans.mapProjectiveResolutionHorizontal_compIso_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Native Ext computation retains the actual conjugated horizontal cochain map. -/
theorem horizontalNatTrans_chainExtAction_conjugate (α : F ⟶ F') (β : G ⟶ G')
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction ((F ⋙ G).mapProjectiveResolution P) ((F' ⋙ G').mapProjectiveResolution P)
        ((F.mapProjectiveResolutionCompIso G P).inv ≫
          (NatTrans.mapProjectiveResolutionHorizontal P α β).hom ≫
          (F'.mapProjectiveResolutionCompIso G' P).hom) (G'.obj (F'.obj Y)) n
        ((ξ.mapExactFunctor F').mapExactFunctor G') =
      ((ξ.mapExactFunctor F).mapExactFunctor G).comp
        (Ext.mk₀ ((α ◫ β).app Y)) (add_zero n) := by
  rw [horizontalNatTrans_conjugate]
  exact horizontalNatTrans_chainExtAction_direct P α β n ξ

end CategoryTheory.ProjectiveResolution

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w'} D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {X Y : C} (P : ProjectiveResolution X)

/-- The actual original identity comparison retains the same native vertical coefficient action. -/
theorem coefficientNatTrans_chainExtAction_identityModel (τ : F ⟶ G)
    (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction (F.mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P))
        (G.mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P))
        (NatTrans.mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P) τ).hom
        (G.obj Y) n (ξ.mapExactFunctor G) =
      chainExtAction (F.mapProjectiveResolution P) (G.mapProjectiveResolution P)
        (NatTrans.mapProjectiveResolution P τ).hom (G.obj Y) n (ξ.mapExactFunctor G) :=
  (coefficientNatTrans_chainExtAction ((𝟭 C).mapProjectiveResolution P) τ n ξ).trans
    (coefficientNatTrans_chainExtAction P τ n ξ).symm

end CategoryTheory.ProjectiveResolution
