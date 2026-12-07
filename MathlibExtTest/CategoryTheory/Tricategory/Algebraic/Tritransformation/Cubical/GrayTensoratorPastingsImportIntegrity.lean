/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Algebraic.Tritransformation.Cubical.GrayTensoratorInverseNaturality
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Tritransformation.Cubical.GrayTensoratorCompositionPastings

/-!
# Typed clients for the inverse Gray tensorator squares and composition pastings

Both naturality squares of the inverse tensorator and both composition pastings
are restated at their own generality: one Gray category, arbitrary objects,
1-cells, 2-cells and 3-cells, and no hypothesis the library does not take.

The clients pin the orientation of each paste rather than only its existence.
For a composite in the first variable the first corridor whiskers the first
tensorator on the right by `η' ▷ₖ g'` and the second corridor whiskers the
second tensorator on the left by `η ▷ₖ g`. For a composite in the second
variable the order of the two tensorators is reversed: the first corridor
carries `tensorator η θ'`, built from the *later* 2-cell, and the second
corridor carries `tensorator η θ`. Each slot is also pinned to the whiskered
isomorphism it is defined to be, so a change of side or of factor would be
visible here.
-/

namespace MathlibExtTest.CubicalGrayTensoratorPastings

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open CategoryTheory.Gurski.CubicalTritransformation
open scoped GrayCategoryStruct

universe xT wT vT uT

variable {T : Type uT} [GrayCategory.{xT, wT, vT} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-! ## Both naturality squares of the inverse tensorator -/

-- First variable: a 3-cell between 2-cells of the first slot.
example {a b c : T} {f f' : a ⟶ b} {g g' : b ⟶ c} {η η' : f ⟶ f'}
    (Γ : η ⟶ η') (θ : g ⟶ g') :
    ((f ◁ₖ θ) ◁ (Γ ▷₃ₖ g')) ≫ (GrayCategory.tensorator η' θ).inv =
      (GrayCategory.tensorator η θ).inv ≫ ((Γ ▷₃ₖ g) ▷ (f' ◁ₖ θ)) :=
  grayTensoratorInvNaturalityLeft Γ θ

-- Second variable: a 3-cell between 2-cells of the second slot.
example {a b c : T} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    {θ θ' : g ⟶ g'} (Δ : θ ⟶ θ') :
    ((f ◁₃ₖ Δ) ▷ (η ▷ₖ g')) ≫ (GrayCategory.tensorator η θ').inv =
      (GrayCategory.tensorator η θ).inv ≫ ((η ▷ₖ g) ◁ (f' ◁₃ₖ Δ)) :=
  grayTensoratorInvNaturalityRight η Δ

/-! ## Composition in the first variable: slots and paste -/

-- The first corridor is the first tensorator, whiskered on the right by `η' ▷ₖ g'`.
example {a b c : T} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') :
    grayTensoratorInvLeftFirstSlot η η' θ =
      whiskerRightIso (GrayCategory.tensorator η θ).symm (η' ▷ₖ g') :=
  rfl

-- The second corridor is the second tensorator, whiskered on the left by `η ▷ₖ g`.
example {a b c : T} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') :
    grayTensoratorInvLeftSecondSlot η η' θ =
      whiskerLeftIso (η ▷ₖ g) (GrayCategory.tensorator η' θ).symm :=
  rfl

-- The inverse tensorator of the composite is that paste, in that order.
example {a b c : T} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') :
    IsTransportedIsoPasting (GrayCategory.tensorator (η ≫ η') θ).symm
      (grayTensoratorInvLeftFirstSlot η η' θ)
      (grayTensoratorInvLeftSecondSlot η η' θ) :=
  grayTensoratorInvLeftPasting η η' θ

-- The same statement with both corridors written out.
example {a b c : T} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') :
    IsTransportedIsoPasting (GrayCategory.tensorator (η ≫ η') θ).symm
      (whiskerRightIso (GrayCategory.tensorator η θ).symm (η' ▷ₖ g'))
      (whiskerLeftIso (η ▷ₖ g) (GrayCategory.tensorator η' θ).symm) :=
  grayTensoratorInvLeftPasting η η' θ

/-! ## Composition in the second variable: slots and paste -/

-- Here the first corridor carries the *later* 2-cell `θ'`, whiskered on the left.
example {a b c : T} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    grayTensoratorInvRightFirstSlot η θ θ' =
      whiskerLeftIso (f ◁ₖ θ) (GrayCategory.tensorator η θ').symm :=
  rfl

-- And the second corridor carries `θ`, whiskered on the right by `f' ◁ₖ θ'`.
example {a b c : T} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    grayTensoratorInvRightSecondSlot η θ θ' =
      whiskerRightIso (GrayCategory.tensorator η θ).symm (f' ◁ₖ θ') :=
  rfl

-- The inverse tensorator of the second-variable composite is that paste.
example {a b c : T} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    IsTransportedIsoPasting (GrayCategory.tensorator η (θ ≫ θ')).symm
      (grayTensoratorInvRightFirstSlot η θ θ')
      (grayTensoratorInvRightSecondSlot η θ θ') :=
  grayTensoratorInvRightPasting η θ θ'

-- The same statement with both corridors written out, showing the reversed order.
example {a b c : T} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    IsTransportedIsoPasting (GrayCategory.tensorator η (θ ≫ θ')).symm
      (whiskerLeftIso (f ◁ₖ θ) (GrayCategory.tensorator η θ').symm)
      (whiskerRightIso (GrayCategory.tensorator η θ).symm (f' ◁ₖ θ')) :=
  grayTensoratorInvRightPasting η θ θ'

/-! ## Exported names -/

#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvNaturalityLeft
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvNaturalityRight
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvLeftFirstSlot
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvLeftSecondSlot
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvLeftPasting
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvRightFirstSlot
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvRightSecondSlot
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvRightPasting

#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvNaturalityLeft
#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvNaturalityRight
#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvLeftPasting
#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorInvRightPasting

end MathlibExtTest.CubicalGrayTensoratorPastings
