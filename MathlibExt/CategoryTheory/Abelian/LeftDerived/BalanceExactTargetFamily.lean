/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.BalanceExactTargetNaturality
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Additive

/-!
# Functor families of exact target balance

Native partial-derived coefficient maps give transformations between the
existing first and second derived bifunctors after target postcomposition.
They preserve identity and composition. The existing balance components
are natural for these transformations.

An arbitrary diagram of exact additive target functors therefore gives
two diagrams of derived bifunctors and a canonical natural transformation
between them. Its components are the first-to-second-variable balance
maps, and its degree-zero components preserve the original unit maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ u₂ v₂ uE vE uD vD uJ vJ

namespace CategoryTheory.Functor

private theorem derived_whisker_exchange
    {A : Type*} [Category* A] [Abelian A] [HasProjectiveResolutions A]
    {E : Type*} [Category* E] [Abelian E]
    {D : Type*} [Category* D] [Abelian D]
    {G G' : A ⥤ E} [G.Additive] [G'.Additive] (α : G ⟶ G')
    {H H' : E ⥤ D} [H.Additive] [H'.Additive] (τ : H ⟶ H') (n : ℕ) :
    NatTrans.leftDerived (whiskerRight α H) n ≫
        NatTrans.leftDerived (whiskerLeft G' τ) n =
      NatTrans.leftDerived (whiskerLeft G τ) n ≫
        NatTrans.leftDerived (whiskerRight α H') n := by
  have h := congrArg (fun η => NatTrans.leftDerived η n)
    (whiskerLeft_comp_whiskerRight α τ).symm
  simpa only [NatTrans.leftDerived_comp] using h

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]

/-- A target transformation acts on the first derived bifunctor through
the native left-derived coefficient maps at every pair of source objects. -/
def leftDerivedBalanceTargetFirstMap
    (H H' : E ⥤ D) [H.Additive] [H'.Additive] (τ : H ⟶ H') (n : ℕ) :
    (F ⋙ (whiskeringRight C₂ E D).obj H).leftDerivedBifunctor n ⟶
      (F ⋙ (whiskeringRight C₂ E D).obj H').leftDerivedBifunctor n where
  app X :=
    { app := fun Y => (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).app X
      naturality := by
        intro Y Y' g
        have h := congrArg (fun α => α.app X) (derived_whisker_exchange (F.flip.map g) τ n)
        simpa only [NatTrans.comp_app] using h }
  naturality := by
    intro X X' f
    apply NatTrans.ext
    funext Y
    change ((F.flip.obj Y ⋙ H).leftDerived n).map f ≫
        (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).app X' =
      (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).app X ≫
        ((F.flip.obj Y ⋙ H').leftDerived n).map f
    exact (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).naturality f

/-- A target transformation acts on the second derived bifunctor through
the corresponding native partial-derived coefficient maps. -/
def leftDerivedBalanceTargetSecondMap
    (H H' : E ⥤ D) [H.Additive] [H'.Additive] (τ : H ⟶ H') (n : ℕ) :
    ((F ⋙ (whiskeringRight C₂ E D).obj H).flip.leftDerivedBifunctor n).flip ⟶
      ((F ⋙ (whiskeringRight C₂ E D).obj H').flip.leftDerivedBifunctor n).flip where
  app X := NatTrans.leftDerived (whiskerLeft (F.obj X) τ) n
  naturality := by
    intro X X' f
    exact derived_whisker_exchange (F.map f) τ n

/-- Every first-map component is exactly the original native coefficient map. -/
@[simp]
theorem leftDerivedBalanceTargetFirstMap_app_app
    (H H' : E ⥤ D) [H.Additive] [H'.Additive] (τ : H ⟶ H') (n : ℕ) (X : C₁) (Y : C₂) :
    ((leftDerivedBalanceTargetFirstMap F H H' τ n).app X).app Y =
      (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).app X := rfl

/-- Every second-map component is the other native partial coefficient map. -/
@[simp]
theorem leftDerivedBalanceTargetSecondMap_app_app
    (H H' : E ⥤ D) [H.Additive] [H'.Additive] (τ : H ⟶ H') (n : ℕ) (X : C₁) (Y : C₂) :
    ((leftDerivedBalanceTargetSecondMap F H H' τ n).app X).app Y =
      (NatTrans.leftDerived (whiskerLeft (F.obj X) τ) n).app Y := rfl

/-- Identity target transformations induce identity first-derived transformations. -/
@[simp]
theorem leftDerivedBalanceTargetFirstMap_id (H : E ⥤ D) [H.Additive] (n : ℕ) :
    leftDerivedBalanceTargetFirstMap F H H (𝟙 H) n = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  simp only [leftDerivedBalanceTargetFirstMap_app_app, whiskerLeft_id',
    NatTrans.leftDerived_id, NatTrans.id_app]

/-- Identity target transformations induce identity second-derived transformations. -/
@[simp]
theorem leftDerivedBalanceTargetSecondMap_id (H : E ⥤ D) [H.Additive] (n : ℕ) :
    leftDerivedBalanceTargetSecondMap F H H (𝟙 H) n = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  simp only [leftDerivedBalanceTargetSecondMap_app_app, whiskerLeft_id',
    NatTrans.leftDerived_id, NatTrans.id_app]

/-- Composition of target transformations is respected in the first variable. -/
@[reassoc]
theorem leftDerivedBalanceTargetFirstMap_comp
    (H H' H'' : E ⥤ D) [H.Additive] [H'.Additive] [H''.Additive]
    (τ : H ⟶ H') (υ : H' ⟶ H'') (n : ℕ) :
    leftDerivedBalanceTargetFirstMap F H H'' (τ ≫ υ) n =
      leftDerivedBalanceTargetFirstMap F H H' τ n ≫
        leftDerivedBalanceTargetFirstMap F H' H'' υ n := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  simp only [leftDerivedBalanceTargetFirstMap_app_app, NatTrans.comp_app,
    whiskerLeft_comp, NatTrans.leftDerived_comp]

/-- Composition of target transformations is respected in the second variable. -/
@[reassoc]
theorem leftDerivedBalanceTargetSecondMap_comp
    (H H' H'' : E ⥤ D) [H.Additive] [H'.Additive] [H''.Additive]
    (τ : H ⟶ H') (υ : H' ⟶ H'') (n : ℕ) :
    leftDerivedBalanceTargetSecondMap F H H'' (τ ≫ υ) n =
      leftDerivedBalanceTargetSecondMap F H H' τ n ≫
        leftDerivedBalanceTargetSecondMap F H' H'' υ n := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  simp only [leftDerivedBalanceTargetSecondMap_app_app, NatTrans.comp_app,
    whiskerLeft_comp, NatTrans.leftDerived_comp]

section ExactTargets

variable [ProjectivePartialExact F]

/-- The canonical balance is natural as a transformation of derived
bifunctors under an arbitrary transformation of exact additive targets. -/
theorem leftDerivedBalanceTargetMap_naturality
    (H H' : E ⥤ D) [H.Additive] [H'.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits H'] [PreservesFiniteColimits H']
    (τ : H ⟶ H') (n : ℕ) :
    leftDerivedBalanceTargetFirstMap F H H' τ n ≫
      (leftDerivedBalanceIso (F ⋙ (whiskeringRight C₂ E D).obj H') n).hom =
        (leftDerivedBalanceIso (F ⋙ (whiskeringRight C₂ E D).obj H) n).hom ≫
          leftDerivedBalanceTargetSecondMap F H H' τ n := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  change (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).app X ≫
      (leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E D).obj H') X Y n).hom =
    (leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E D).obj H) X Y n).hom ≫
      (NatTrans.leftDerived (whiskerLeft (F.obj X) τ) n).app Y
  exact leftDerivedBalanceObjectIso_exact_target_naturality F H H' τ X Y n

end ExactTargets

section Families

variable {J : Type uJ} [Category.{vJ} J] (T : J ⥤ (E ⥤ D))
  [∀ j : J, (T.obj j).Additive]

/-- A target-functor diagram gives a diagram of the existing first-derived
bifunctors, with its maps defined by the native coefficient transformations. -/
def leftDerivedBalanceTargetFirstFamily (n : ℕ) : J ⥤ (C₁ ⥤ C₂ ⥤ D) where
  obj j := (F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)).leftDerivedBifunctor n
  map f := leftDerivedBalanceTargetFirstMap F _ _ (T.map f) n
  map_id j := by
    rw [T.map_id, leftDerivedBalanceTargetFirstMap_id]
  map_comp f g := by
    rw [T.map_comp, leftDerivedBalanceTargetFirstMap_comp]

/-- The same target diagram gives the second-derived bifunctor diagram.
Its unit and composition laws are the native coefficient-map laws. -/
def leftDerivedBalanceTargetSecondFamily (n : ℕ) : J ⥤ (C₁ ⥤ C₂ ⥤ D) where
  obj j := ((F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)).flip.leftDerivedBifunctor n).flip
  map f := leftDerivedBalanceTargetSecondMap F _ _ (T.map f) n
  map_id j := by
    rw [T.map_id, leftDerivedBalanceTargetSecondMap_id]
  map_comp f g := by
    rw [T.map_comp, leftDerivedBalanceTargetSecondMap_comp]

/-- The first-family map is the existing first coefficient transformation. -/
@[simp]
theorem leftDerivedBalanceTargetFirstFamily_map (n : ℕ) {j k : J} (f : j ⟶ k) :
    (leftDerivedBalanceTargetFirstFamily F T n).map f =
      leftDerivedBalanceTargetFirstMap F (T.obj j) (T.obj k) (T.map f) n := rfl

/-- The second-family map is the existing second coefficient transformation. -/
@[simp]
theorem leftDerivedBalanceTargetSecondFamily_map (n : ℕ) {j k : J} (f : j ⟶ k) :
    (leftDerivedBalanceTargetSecondFamily F T n).map f =
      leftDerivedBalanceTargetSecondMap F (T.obj j) (T.obj k) (T.map f) n := rfl

variable [ProjectivePartialExact F]
  [∀ j : J, PreservesFiniteLimits (T.obj j)]
  [∀ j : J, PreservesFiniteColimits (T.obj j)]

/-- The first-to-second-variable balance maps form a natural transformation
on every diagram of exact additive target functors. -/
def leftDerivedBalanceTargetFamilyHom (n : ℕ) :
    leftDerivedBalanceTargetFirstFamily F T n ⟶ leftDerivedBalanceTargetSecondFamily F T n where
  app j := (leftDerivedBalanceIso (F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)) n).hom
  naturality f := leftDerivedBalanceTargetMap_naturality F _ _ (T.map f) n

/-- A family component is exactly the canonical derived-bifunctor balance hom. -/
@[simp]
theorem leftDerivedBalanceTargetFamilyHom_app (n : ℕ) (j : J) :
    (leftDerivedBalanceTargetFamilyHom F T n).app j =
      (leftDerivedBalanceIso (F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)) n).hom := rfl

/-- The balance transformation of a target family is invertible, since
all its canonical balance components are invertible. -/
instance leftDerivedBalanceTargetFamilyHom_isIso (n : ℕ) :
    IsIso (leftDerivedBalanceTargetFamilyHom F T n) := by
  let i : leftDerivedBalanceTargetFirstFamily F T n ≅ leftDerivedBalanceTargetSecondFamily F T n :=
    NatIso.ofComponents
      (fun j => leftDerivedBalanceIso (F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)) n)
      (fun f => leftDerivedBalanceTargetMap_naturality F _ _ (T.map f) n)
  change IsIso i.hom
  infer_instance

/-- In degree zero every component of the family transformation retains
the original two fromLeftDerivedZero maps of its target-composed bifunctor. -/
@[reassoc]
theorem leftDerivedBalanceTargetFamilyHom_unit (j : J) (X : C₁) (Y : C₂) :
    (((leftDerivedBalanceTargetFamilyHom F T 0).app j).app X).app Y ≫
      ((F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)).obj X).fromLeftDerivedZero.app Y =
        ((F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)).flip.obj Y).fromLeftDerivedZero.app X := by
  change (leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)) X Y 0).hom ≫
      ((F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)).obj X).fromLeftDerivedZero.app Y = _
  exact leftDerivedBalanceObjectIso_unit (F ⋙ (whiskeringRight C₂ E D).obj (T.obj j)) X Y

end Families

end CategoryTheory.Functor
