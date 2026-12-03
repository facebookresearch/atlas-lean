/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.ForgetMonadic
public import Mathlib.CategoryTheory.Adjunction.Lifting.Left
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Lax transport followed by restriction of internal modules

For a lax monoidal `G : D ⥤ C` and an actual monoid map `u : A ⟶ G(B)`,
construct the functor on the existing `Mod` carriers. In closed categories
with coequalizers, its left adjoint is derived by monadic adjoint lifting;
neither monadicity nor the desired module adjunction is an input.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u₁ u₂ v₁ v₂

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Obj

namespace CategoryTheory.SymmetricLaxModuleTransport

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]
  (G : D ⥤ C) [G.LaxMonoidal]

/-- Transport the actual left-module action by `G`, then restrict scalars. -/
def rightFunctor {A : Mon C} {B : Mon D}
    (u : A ⟶ (Functor.mapMon G).obj B) :
    Mod D B.X ⥤ Mod C A.X := by
  exact @Functor.mapMod D _ _ C _ _ G _ B.X B.mon ⋙
    @Mod.comap C _ _ C _ _ A.X ((Functor.mapMon G).obj B).X
      A.mon ((Functor.mapMon G).obj B).mon u.hom u.isMonHom_hom

variable {A : Mon C} {B : Mon D}
  (u : A ⟶ (Functor.mapMon G).obj B)

@[simp]
theorem rightFunctor_obj (N : Mod D B.X) :
    ((rightFunctor G u).obj N).X = G.obj N.X :=
  rfl

/-- The original action, tensorator, and restriction map are retained. -/
theorem rightFunctor_action (N : Mod D B.X) :
    ((rightFunctor G u).obj N).mod.smul =
      (u.hom ▷ G.obj N.X) ≫
        Functor.LaxMonoidal.μ G B.X N.X ≫ G.map N.mod.smul :=
  rfl

@[simp]
theorem rightFunctor_map {N N' : Mod D B.X} (f : N ⟶ N') :
    ((rightFunctor G u).map f).hom = G.map f.hom :=
  rfl

/-- The carrier square commutes by definition on objects and morphisms. -/
theorem rightFunctor_forget :
    rightFunctor G u ⋙ Mod.forget (D := C) A.X =
      Mod.forget (D := D) B.X ⋙ G :=
  rfl

section OrdinaryLift

variable [MonoidalClosed C] [MonoidalClosed D]
  [HasCoequalizers C] [HasCoequalizers D] {F : C ⥤ D}

/-- Derive the actual module right-adjoint structure from the coefficient
adjunction and the original free-module construction. -/
theorem rightFunctorIsRightAdjoint (adj : F ⊣ G) :
    (rightFunctor G u).IsRightAdjoint := by
  let : Monad.PreservesColimitOfIsReflexivePair (tensorLeft A.X) :=
    { out := fun {X Y} f g _ => by infer_instance }
  let : Monad.PreservesColimitOfIsReflexivePair (tensorLeft B.X) :=
    { out := fun {X Y} f g _ => by infer_instance }
  let : MonadicRightAdjoint (Mod.forget (D := C) A.X) :=
    moduleForgetMonadic A.X
  let : (Mod.forget (D := D) B.X).IsRightAdjoint :=
    (Mod.freeForgetAdjunction B.X).isRightAdjoint
  let : G.IsRightAdjoint := adj.isRightAdjoint
  let : HasReflexiveCoequalizers (Mod D B.X) :=
    moduleHasReflexiveCoequalizers B.X
  exact isRightAdjoint_square_lift_monadic
    (rightFunctor G u) (Mod.forget (D := C) A.X)
    (Mod.forget (D := D) B.X) G
    (eqToIso (rightFunctor_forget G u).symm)

/-- The constructed left module functor. -/
def moduleLeftFunctor (adj : F ⊣ G) :
    Mod C A.X ⥤ Mod D B.X := by
  letI : (rightFunctor G u).IsRightAdjoint :=
    rightFunctorIsRightAdjoint G u adj
  exact (rightFunctor G u).leftAdjoint

/-- The actual constructed module adjunction. -/
def moduleAdjunction (adj : F ⊣ G) :
    moduleLeftFunctor G u adj ⊣ rightFunctor G u := by
  letI : (rightFunctor G u).IsRightAdjoint :=
    rightFunctorIsRightAdjoint G u adj
  exact Adjunction.ofIsRightAdjoint (rightFunctor G u)

/-- The underlying comparison is the mate of the actual lifted unit. -/
def moduleUnderlyingComparison (adj : F ⊣ G) :
    Mod.forget (D := C) A.X ⋙ F ⟶
      moduleLeftFunctor G u adj ⋙ Mod.forget (D := D) B.X where
  app M := (adj.homEquiv M.X _).symm
    ((moduleAdjunction G u adj).unit.app M).hom
  naturality {M N} f := by
    exact adj.homEquiv_naturality_right_square f.hom
      ((moduleAdjunction G u adj).unit.app N).hom
      ((moduleAdjunction G u adj).unit.app M).hom
      ((moduleLeftFunctor G u adj).map f).hom
      (congrArg Mod.Hom.hom ((moduleAdjunction G u adj).unit.naturality f))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison and coefficient unit reconstruct the actual lifted unit. -/
theorem moduleUnderlyingComparison_unit (adj : F ⊣ G) (M : Mod C A.X) :
    adj.unit.app M.X ≫ G.map ((moduleUnderlyingComparison G u adj).app M) =
      ((moduleAdjunction G u adj).unit.app M).hom := by
  exact (adj.homEquiv M.X ((moduleLeftFunctor G u adj).obj M).X).apply_symm_apply
    ((moduleAdjunction G u adj).unit.app M).hom

/-- The comparison and lifted counit reconstruct the original coefficient
counit. This follows from the actual lifted right triangle. -/
theorem moduleUnderlyingComparison_counit (adj : F ⊣ G) (N : Mod D B.X) :
    (moduleUnderlyingComparison G u adj).app ((rightFunctor G u).obj N) ≫
      ((moduleAdjunction G u adj).counit.app N).hom =
        adj.counit.app N.X := by
  have h :
      ((moduleAdjunction G u adj).unit.app ((rightFunctor G u).obj N)).hom ≫
        G.map ((moduleAdjunction G u adj).counit.app N).hom = 𝟙 (G.obj N.X) :=
    congrArg Mod.Hom.hom ((moduleAdjunction G u adj).right_triangle_components N)
  calc
    _ = (adj.homEquiv (G.obj N.X) N.X).symm
        (((moduleAdjunction G u adj).unit.app ((rightFunctor G u).obj N)).hom ≫
          G.map ((moduleAdjunction G u adj).counit.app N).hom) :=
      (adj.homEquiv_naturality_right_symm _ _).symm
    _ = (adj.homEquiv (G.obj N.X) N.X).symm (𝟙 (G.obj N.X)) :=
      congrArg (adj.homEquiv (G.obj N.X) N.X).symm h
    _ = adj.counit.app N.X := by simp only [Adjunction.homEquiv_counit,
      Functor.map_id, Category.id_comp]

end OrdinaryLift

end CategoryTheory.SymmetricLaxModuleTransport

end
