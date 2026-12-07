/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Struct
public import Mathlib.CategoryTheory.Products.Associator

/-!
# Associator and unitors for the locally three-discrete tricategory

The original bicategory associator and unitors are ordinary natural isomorphisms of hom-category
functors. This file lifts them through the locally discrete pseudofunctor API and rebases their
endpoints to the generic tricategory composites `compL`, `compR`, `unitL`, and `unitR`.

Reference functors, natural isomorphisms, and endpoint equalities are private. Three typed
equivalence factories provide the value boundary for the public universe-polymorphic
`TricategoryData.{w,w,v,u}` instance with component projection lemmas. The repeated `w` is
the native universe of Mathlib's equality-cell wrapper, not a restriction on the bicategory.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w v u

namespace LocallyThreeDiscrete

variable {B : Type u} [Bicategory.{w, v} B]

private theorem discreteEndomorphism_heq {T : Type*} {x y : T}
    (h : x = y) (p : Discrete.Hom x x) (q : Discrete.Hom y y) : HEq p q := by
  cases h
  cases p
  cases q
  rfl

/-! ## Ordinary functors and natural isomorphisms -/

private def assocLeftFunctor (a b c d : LocallyThreeDiscrete B) :
    (a.as ⟶ b.as) × (b.as ⟶ c.as) × (c.as ⟶ d.as) ⥤ (a.as ⟶ d.as) :=
  prod.inverseAssociator (a.as ⟶ b.as) (b.as ⟶ c.as) (c.as ⟶ d.as) ⋙
    (horizontalCompFunctor a b c).prod (𝟭 (c.as ⟶ d.as)) ⋙
      horizontalCompFunctor a c d

private def assocRightFunctor (a b c d : LocallyThreeDiscrete B) :
    (a.as ⟶ b.as) × (b.as ⟶ c.as) × (c.as ⟶ d.as) ⥤ (a.as ⟶ d.as) :=
  (𝟭 (a.as ⟶ b.as)).prod (horizontalCompFunctor b c d) ⋙
    horizontalCompFunctor a b d

private def associatorNatIso (a b c d : LocallyThreeDiscrete B) :
    assocLeftFunctor a b c d ≅ assocRightFunctor a b c d :=
  NatIso.ofComponents (fun X => α_ X.1 X.2.1 X.2.2) (by
    intro X Y f
    dsimp [assocLeftFunctor, assocRightFunctor, horizontalCompFunctor,
      Bicategory.precomposing, Bicategory.precomp]
    simp only [Category.assoc]
    change
      (((f.1 ▷ X.2.1) ≫ (Y.1 ◁ f.2.1)) ▷ X.2.2) ≫
          ((Y.1 ≫ Y.2.1) ◁ f.2.2) ≫ (α_ Y.1 Y.2.1 Y.2.2).hom =
        (α_ X.1 X.2.1 X.2.2).hom ≫
          (f.1 ▷ (X.2.1 ≫ X.2.2)) ≫
          (Y.1 ◁ ((f.2.1 ▷ X.2.2) ≫ (Y.2.1 ◁ f.2.2)))
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right,
      associator_naturality_middle_assoc, associator_naturality_left_assoc])

private def leftUnitFunctor (a b : LocallyThreeDiscrete B) :
    (a.as ⟶ b.as) ⥤ (a.as ⟶ b.as) :=
  Bicategory.precomp b.as (𝟙 a.as)

private def rightUnitFunctor (a b : LocallyThreeDiscrete B) :
    (a.as ⟶ b.as) ⥤ (a.as ⟶ b.as) :=
  Bicategory.postcomp a.as (𝟙 b.as)

/-! ## Endpoint comparisons -/

private theorem compL_eq_assocLeftLift (a b c d : LocallyThreeDiscrete B) :
    TricategoryStruct.compL a b c d =
      (assocLeftFunctor a b c d).toLocallyDiscretePseudofunctor₃ := by
  apply Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
    (K := LocallyDiscrete (a.as ⟶ d.as))
  apply PrelaxFunctor.ext'
  · rfl
  · intro X Y f
    exact HEq.rfl
  · intro X Y f g η
    exact heq_of_eq (Subsingleton.elim _ _)

private theorem compR_eq_assocRightLift (a b c d : LocallyThreeDiscrete B) :
    TricategoryStruct.compR a b c d =
      (assocRightFunctor a b c d).toLocallyDiscretePseudofunctor₃ := by
  apply Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
    (K := LocallyDiscrete (a.as ⟶ d.as))
  apply PrelaxFunctor.ext'
  · rfl
  · intro X Y f
    exact HEq.rfl
  · intro X Y f g η
    exact heq_of_eq (Subsingleton.elim _ _)

private theorem unitL_eq_leftUnitLift (a b : LocallyThreeDiscrete B) :
    TricategoryStruct.unitL a b = (leftUnitFunctor a b).toPseudofunctor := by
  apply Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
    (K := LocallyDiscrete (a.as ⟶ b.as))
  apply PrelaxFunctor.ext'
  · rfl
  · intro X Y f
    apply heq_of_eq
    apply Discrete.ext
    change
      ((compPseudofunctor a a b).map
        (X := (𝟙 a, X)) (Y := (𝟙 a, Y)) (𝟙 (𝟙 a), f)).as =
        ((leftUnitFunctor a b).toPseudofunctor.map f).as
    simp only [compPseudofunctor, Functor.toLocallyDiscretePseudofunctor₂_map,
      Functor.toPseudofunctor_map]
    change (horizontalCompFunctor a a b).map
      (𝟙 (𝟙 a.as) ×ₘ f.as) = (leftUnitFunctor a b).map f.as
    simp [horizontalCompFunctor, leftUnitFunctor, Bicategory.precomposing,
      Bicategory.precomp]
  · intro X Y f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    apply discreteEndomorphism_heq
    change
      ((compPseudofunctor a a b).map
        (X := (𝟙 a, X)) (Y := (𝟙 a, Y)) (𝟙 (𝟙 a), f)).as =
        ((leftUnitFunctor a b).toPseudofunctor.map f).as
    simp only [compPseudofunctor, Functor.toLocallyDiscretePseudofunctor₂_map,
      Functor.toPseudofunctor_map]
    change (horizontalCompFunctor a a b).map
      (𝟙 (𝟙 a.as) ×ₘ f.as) = (leftUnitFunctor a b).map f.as
    simp [horizontalCompFunctor, leftUnitFunctor, Bicategory.precomposing,
      Bicategory.precomp]

private theorem unitR_eq_rightUnitLift (a b : LocallyThreeDiscrete B) :
    TricategoryStruct.unitR a b = (rightUnitFunctor a b).toPseudofunctor := by
  apply Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
    (K := LocallyDiscrete (a.as ⟶ b.as))
  apply PrelaxFunctor.ext'
  · rfl
  · intro X Y f
    apply heq_of_eq
    apply Discrete.ext
    change
      ((compPseudofunctor a b b).map
        (X := (X, 𝟙 b)) (Y := (Y, 𝟙 b)) (f, 𝟙 (𝟙 b))).as =
        ((rightUnitFunctor a b).toPseudofunctor.map f).as
    simp only [compPseudofunctor, Functor.toLocallyDiscretePseudofunctor₂_map,
      Functor.toPseudofunctor_map]
    change (horizontalCompFunctor a b b).map
      (f.as ×ₘ 𝟙 (𝟙 b.as)) = (rightUnitFunctor a b).map f.as
    simp [horizontalCompFunctor, rightUnitFunctor, Bicategory.precomposing,
      Bicategory.precomp, Bicategory.postcomp]
  · intro X Y f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    apply discreteEndomorphism_heq
    change
      ((compPseudofunctor a b b).map
        (X := (X, 𝟙 b)) (Y := (Y, 𝟙 b)) (f, 𝟙 (𝟙 b))).as =
        ((rightUnitFunctor a b).toPseudofunctor.map f).as
    simp only [compPseudofunctor, Functor.toLocallyDiscretePseudofunctor₂_map,
      Functor.toPseudofunctor_map]
    change (horizontalCompFunctor a b b).map
      (f.as ×ₘ 𝟙 (𝟙 b.as)) = (rightUnitFunctor a b).map f.as
    simp [horizontalCompFunctor, rightUnitFunctor, Bicategory.precomposing,
      Bicategory.precomp, Bicategory.postcomp]

/-! ## Lifted equivalences -/

/-- The original associator lifted to the generic tricategory composition endpoints. -/
@[no_expose]
def associatorEquivalence (a b c d : LocallyThreeDiscrete B) :
    Bicategory.Equivalence (TricategoryStruct.compL a b c d)
      (TricategoryStruct.compR a b c d) :=
  Bicategory.Equivalence.rebase
    (compL_eq_assocLeftLift a b c d) (compR_eq_assocRightLift a b c d)
    (NatIso.toLocallyDiscreteEquivalence₃ (associatorNatIso a b c d))

/-- The original left unitor lifted to the generic tricategory unit endpoint. -/
@[no_expose]
def leftUnitorEquivalence (a b : LocallyThreeDiscrete B) :
    Bicategory.Equivalence (TricategoryStruct.unitL a b) (Pseudofunctor.id (a ⟶ b)) :=
  Bicategory.Equivalence.rebase
    (unitL_eq_leftUnitLift a b)
    (Functor.toPseudofunctor_id (a.as ⟶ b.as)).symm
    (NatIso.toLocallyDiscreteEquivalence (Bicategory.leftUnitorNatIso a.as b.as))

/-- The original right unitor lifted to the generic tricategory unit endpoint. -/
@[no_expose]
def rightUnitorEquivalence (a b : LocallyThreeDiscrete B) :
    Bicategory.Equivalence (TricategoryStruct.unitR a b) (Pseudofunctor.id (a ⟶ b)) :=
  Bicategory.Equivalence.rebase
    (unitR_eq_rightUnitLift a b)
    (Functor.toPseudofunctor_id (a.as ⟶ b.as)).symm
    (NatIso.toLocallyDiscreteEquivalence (Bicategory.rightUnitorNatIso a.as b.as))

/-- The associator and unitors of the locally three-discrete tricategory. -/
instance tricategoryData : TricategoryData.{w, w, v, u} (LocallyThreeDiscrete B) where
  associator := associatorEquivalence _ _ _ _
  leftUnitor := leftUnitorEquivalence _ _
  rightUnitor := rightUnitorEquivalence _ _

/-! ## Component projections -/

/-- The lifted associator unwraps to the original bicategory associator. -/
@[simp]
theorem associator_hom_app {a b c d : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TricategoryData.associator.hom.app (f, g, h)) =
      (α_ f.as g.as h.as).hom.toLoc := by
  apply Pseudofunctor.rebase_hom_app
  exact HEq.rfl

/-- A typed public projection of the actual inverse associator component. -/
abbrev associatorInverseComponent {a b c d : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : f ≫ (g ≫ h) ⟶ (f ≫ g) ≫ h :=
  (TricategoryData.associator (B := LocallyThreeDiscrete B)
    (a := a) (b := b) (c := c) (d := d)).inv.app (f, g, h)

/-- The inverse lifted associator unwraps to the original inverse associator. -/
@[simp]
theorem associator_inv_app {a b c d : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TricategoryData.associator.inv.app (f, g, h)) =
      (α_ f.as g.as h.as).inv.toLoc := by
  apply Pseudofunctor.rebase_inv_app
  exact HEq.rfl

/-- The lifted left unitor unwraps to the original bicategory left unitor. -/
@[simp]
theorem leftUnitor_hom_app {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.leftUnitor.hom.app f = (λ_ f.as).hom.toLoc := by
  apply Pseudofunctor.rebase_hom_app
  exact HEq.rfl

/-- The inverse lifted left unitor unwraps to the original inverse left unitor. -/
@[simp]
theorem leftUnitor_inv_app {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.leftUnitor.inv.app f = (λ_ f.as).inv.toLoc := by
  apply Pseudofunctor.rebase_inv_app
  exact HEq.rfl

/-- The lifted right unitor unwraps to the original bicategory right unitor. -/
@[simp]
theorem rightUnitor_hom_app {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.rightUnitor.hom.app f = (ρ_ f.as).hom.toLoc := by
  apply Pseudofunctor.rebase_hom_app
  exact HEq.rfl

/-- The inverse lifted right unitor unwraps to the original inverse right unitor. -/
@[simp]
theorem rightUnitor_inv_app {a b : LocallyThreeDiscrete B} (f : a ⟶ b) :
    TricategoryData.rightUnitor.inv.app f = (ρ_ f.as).inv.toLoc := by
  apply Pseudofunctor.rebase_inv_app
  exact HEq.rfl

end LocallyThreeDiscrete

end CategoryTheory
