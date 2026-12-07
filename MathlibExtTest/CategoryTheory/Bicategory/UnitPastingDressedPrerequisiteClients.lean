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

public import MathlibExt.CategoryTheory.Bicategory.DressedEq
public import MathlibExt.CategoryTheory.Bicategory.UnitPastingParts
public import MathlibExt.CategoryTheory.Bicategory.UnitPastingReceiver
public import MathlibExt.CategoryTheory.Bicategory.UnitPastingMiddleHom
public import MathlibExt.CategoryTheory.Bicategory.UnitPastingMiddleReceiver
public import MathlibExt.CategoryTheory.Bicategory.AssociativeUnitActions.Coherence

/-!
# Clients for the dressed-square and unit-pasting prerequisites

Arbitrary-data clients for the two lower prerequisite families used by
tricategory composition and naturality arguments:

* iso-dressed squares of 2-cells (`IsoDressedEq₂`) and the equivalence-dressed
  square of 1-cells (`EquivDressedEq₁`), with the transfer operations
  (reflexivity, symmetry, horizontal and vertical pasting, whiskering on both
  sides, and the two cancellation forms);
* the left unit pasting word split into prefix, middle and tail, its middle
  hom form, and the receiver-transported heterogeneous comparisons;
* naturality and associativity of the canonical identity caps.

Each client keeps the full generality of the library statement: an arbitrary
bicategory in arbitrary universes, arbitrary objects, 1-cells and 2-cells, and
no extra hypotheses beyond the ones the library lemma takes.
-/

@[expose] public section

namespace MathlibExtTest.UnitPastingDressedPrerequisites

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Bicategory.AssociativeUnitActions

universe w v u

section Visibility

/-! ### Exported names

Every public declaration of the six modules, named at its exact path. -/

#check @CategoryTheory.Bicategory.IsoDressedEq₂
#check @CategoryTheory.Bicategory.IsoDressedEq₂.of_eq
#check @CategoryTheory.Bicategory.IsoDressedEq₂.to_eq
#check @CategoryTheory.Bicategory.IsoDressedEq₂.refl
#check @CategoryTheory.Bicategory.IsoDressedEq₂.refl_iff_eq
#check @CategoryTheory.Bicategory.IsoDressedEq₂.symm
#check @CategoryTheory.Bicategory.IsoDressedEq₂.trans
#check @CategoryTheory.Bicategory.IsoDressedEq₂.vcomp
#check @CategoryTheory.Bicategory.IsoDressedEq₂.bicategoricalComp
#check @CategoryTheory.Bicategory.IsoDressedEq₂.hcomp
#check @CategoryTheory.Bicategory.IsoDressedEq₂.of_iso
#check @CategoryTheory.Bicategory.IsoDressedEq₂.whiskerRight
#check @CategoryTheory.Bicategory.IsoDressedEq₂.whiskerLeft
#check @CategoryTheory.Bicategory.IsoDressedEq₂.cancelR
#check @CategoryTheory.Bicategory.IsoDressedEq₂.cancelL
#check @CategoryTheory.Bicategory.EquivDressedEq₁
#check @CategoryTheory.Bicategory.EquivDressedEq₁.of_homs_mid

#check @CategoryTheory.Bicategory.leftUnitPrefix
#check @CategoryTheory.Bicategory.leftUnitMiddle
#check @CategoryTheory.Bicategory.leftUnitTail
#check @CategoryTheory.Bicategory.leftUnitPasting_split
#check @CategoryTheory.Bicategory.leftUnitPrefix_HEq
#check @CategoryTheory.Bicategory.leftUnitMiddle_HEq
#check @CategoryTheory.Bicategory.leftUnitTail_HEq
#check @CategoryTheory.Bicategory.rightUnitPasting_HEq_of_receiver_eq
#check @CategoryTheory.Bicategory.leftUnitPasting_HEq_of_receiver_eq
#check @CategoryTheory.Bicategory.leftUnitMiddleHom
#check @CategoryTheory.Bicategory.leftUnitMiddle_eq_hom
#check @CategoryTheory.Bicategory.leftUnitMiddleHom_HEq
#check @CategoryTheory.Bicategory.leftUnitMiddleHom_HEq_of_receiver_eq

#check @CategoryTheory.Bicategory.AssociativeUnitActions.leftCanonical_natural
#check @CategoryTheory.Bicategory.AssociativeUnitActions.rightCanonical_natural
#check @CategoryTheory.Bicategory.AssociativeUnitActions.leftCanonical_assoc
#check @CategoryTheory.Bicategory.AssociativeUnitActions.rightCanonical_assoc
#check @CategoryTheory.Bicategory.AssociativeUnitActions.middleCanonical_assoc

end Visibility

section DressedSquares

variable {B : Type u} [Bicategory.{w, v} B]

/-- A homogeneous equality of 2-cells is a dressed square with reflexive
sides, and the dressed square gives the equality back. -/
example {x y : B} {s t : x ⟶ y} {η θ : s ⟶ t} :
    IsoDressedEq₂ (Iso.refl s) (Iso.refl t) η θ ↔ η = θ :=
  IsoDressedEq₂.refl_iff_eq

/-- The reflexive dressed square of an arbitrary 2-cell. -/
example {x y : B} {s t : x ⟶ y} (η : s ⟶ t) :
    IsoDressedEq₂ (Iso.refl s) (Iso.refl t) η η :=
  IsoDressedEq₂.refl η

/-- Dressing an equality of 2-cells. -/
example {x y : B} {s t : x ⟶ y} {η θ : s ⟶ t} (h : η = θ) :
    IsoDressedEq₂ (Iso.refl s) (Iso.refl t) η θ :=
  IsoDressedEq₂.of_eq h

/-- Reading an equality off a reflexively dressed square. -/
example {x y : B} {s t : x ⟶ y} {η θ : s ⟶ t}
    (d : IsoDressedEq₂ (Iso.refl s) (Iso.refl t) η θ) : η = θ :=
  IsoDressedEq₂.to_eq d

/-- Inverting the two side isomorphisms of a dressed square. -/
example {x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y} {s : s₁ ≅ s₂} {t : t₁ ≅ t₂}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} (d : IsoDressedEq₂ s t η θ) :
    IsoDressedEq₂ s.symm t.symm θ η :=
  IsoDressedEq₂.symm d

/-- Horizontal composition of two dressed squares along their sides. -/
example {x y : B} {s₁ t₁ s₂ t₂ s₃ t₃ : x ⟶ y}
    {s : s₁ ≅ s₂} {t : t₁ ≅ t₂} {s' : s₂ ≅ s₃} {t' : t₂ ≅ t₃}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} {κ : s₃ ⟶ t₃}
    (d₁ : IsoDressedEq₂ s t η θ) (d₂ : IsoDressedEq₂ s' t' θ κ) :
    IsoDressedEq₂ (s ≪≫ s') (t ≪≫ t') η κ :=
  IsoDressedEq₂.trans d₁ d₂

/-- Vertical pasting of two dressed squares sharing the middle side. -/
example {x y : B} {s₁ t₁ m₁ m₂ s₂ t₂ : x ⟶ y}
    {s : s₁ ≅ s₂} {m : m₁ ≅ m₂} {t : t₁ ≅ t₂}
    {η₁ : s₁ ⟶ m₁} {θ₁ : s₂ ⟶ m₂} {η₂ : m₁ ⟶ t₁} {θ₂ : m₂ ⟶ t₂}
    (d₁ : IsoDressedEq₂ s m η₁ θ₁) (d₂ : IsoDressedEq₂ m t η₂ θ₂) :
    IsoDressedEq₂ s t (η₁ ≫ η₂) (θ₁ ≫ θ₂) :=
  IsoDressedEq₂.vcomp d₁ d₂

/-- Every 1-cell isomorphism dresses its own forward map against the
identity: the entry point used by the tricategory consumers. -/
example {x y : B} {f g : x ⟶ y} (α : f ≅ g) :
    IsoDressedEq₂ α (Iso.refl g) α.hom (𝟙 g) :=
  IsoDressedEq₂.of_iso α

/-- Whiskering a dressed square on the right by an arbitrary 1-cell. -/
example {x y z : B} {s₁ t₁ s₂ t₂ : x ⟶ y} {s : s₁ ≅ s₂} {t : t₁ ≅ t₂}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} (k : y ⟶ z) (d : IsoDressedEq₂ s t η θ) :
    IsoDressedEq₂ (whiskerRightIso s k) (whiskerRightIso t k)
      (whiskerRight η k) (whiskerRight θ k) :=
  IsoDressedEq₂.whiskerRight k d

/-- Whiskering a dressed square on the left by an arbitrary 1-cell. -/
example {w' x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y} {s : s₁ ≅ s₂} {t : t₁ ≅ t₂}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} (j : w' ⟶ x) (d : IsoDressedEq₂ s t η θ) :
    IsoDressedEq₂ (whiskerLeftIso j s) (whiskerLeftIso j t)
      (whiskerLeft j η) (whiskerLeft j θ) :=
  IsoDressedEq₂.whiskerLeft j d

/-- Cancelling the target side of a dressed square on the right. -/
example {x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y} {s : s₁ ≅ s₂} {t : t₁ ≅ t₂}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} (d : IsoDressedEq₂ s t η θ) :
    (s.hom ≫ θ) ≫ t.inv = η :=
  IsoDressedEq₂.cancelR d

/-- Solving a dressed square for its second 2-cell. -/
example {x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y} {s : s₁ ≅ s₂} {t : t₁ ≅ t₂}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} (d : IsoDressedEq₂ s t η θ) :
    θ = s.inv ≫ η ≫ t.hom :=
  IsoDressedEq₂.cancelL d

/-- The reflexive 1-cell dressed square of two composable equivalences. -/
example {a m b : B} (sa : Bicategory.Equivalence a m)
    (tb : Bicategory.Equivalence m b) :
    EquivDressedEq₁ sa tb sa.hom tb.hom :=
  EquivDressedEq₁.of_homs_mid sa tb

end DressedSquares

section CanonicalCaps

variable {B : Type u} [Bicategory.{w, v} B]

/-- Naturality of the left identity cap in an arbitrary invertible 2-cell. -/
example {A C : B} {x : A ⟶ A} (u : x ≅ 𝟙 A) {f g : A ⟶ C} (i : f ≅ g) :
    whiskerLeftIso x i ≪≫ leftCanonical x u g = leftCanonical x u f ≪≫ i :=
  leftCanonical_natural u i

/-- Naturality of the right identity cap in an arbitrary invertible 2-cell. -/
example {A C : B} {x : C ⟶ C} (u : x ≅ 𝟙 C) {f g : A ⟶ C} (i : f ≅ g) :
    whiskerRightIso i x ≪≫ rightCanonical x u g = rightCanonical x u f ≪≫ i :=
  rightCanonical_natural u i

/-- The initial identity cap commutes with the associator. -/
example {A C D : B} {x : A ⟶ A} (u : x ≅ 𝟙 A) (f : A ⟶ C) (g : C ⟶ D) :
    (α_ x f g) ≪≫ leftCanonical x u (f ≫ g) =
      whiskerRightIso (leftCanonical x u f) g :=
  leftCanonical_assoc u f g

/-- The final identity cap commutes with the associator. -/
example {A C D : B} (f : A ⟶ C) (g : C ⟶ D) {x : D ⟶ D} (u : x ≅ 𝟙 D) :
    (α_ f g x) ≪≫ whiskerLeftIso f (rightCanonical x u g) =
      rightCanonical x u (f ≫ g) :=
  rightCanonical_assoc f g u

/-- Both routes removing the same intermediate identity side agree. -/
example {A C D : B} (f : A ⟶ C) {x : C ⟶ C} (u : x ≅ 𝟙 C) (g : C ⟶ D) :
    (α_ f x g) ≪≫ whiskerLeftIso f (leftCanonical x u g) =
      whiskerRightIso (rightCanonical x u f) g :=
  middleCanonical_assoc f u g

end CanonicalCaps

section Axioms

/-! ### Axiom audit -/

#print axioms CategoryTheory.Bicategory.IsoDressedEq₂.vcomp
#print axioms CategoryTheory.Bicategory.IsoDressedEq₂.cancelL
#print axioms CategoryTheory.Bicategory.leftUnitPasting_split
#print axioms CategoryTheory.Bicategory.leftUnitMiddleHom_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.AssociativeUnitActions.middleCanonical_assoc

end Axioms

end MathlibExtTest.UnitPastingDressedPrerequisites
