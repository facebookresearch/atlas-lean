/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Algebraic.Tritransformation.Cubical.GraySwappedCompositionTransport

/-!
# Typed clients for the swapped Gray composition comparisons

Both exported theorems are restated at their own generality: one Gray
category, arbitrary objects and pairs of 1-cells, and no hypothesis the
library does not take.

The composite read here is the strict product swap followed by Gray
composition, `(Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
(GrayCategory.compPseudofunctor a b c)`, so its arguments are pairs in the
swapped order `(b ⟶ c) × (a ⟶ b)`. The compositor statement keeps its crossing
hypothesis exactly as the library takes it — about `GrayCategory.tensorator
β.2 α.1`, that is the *second* component of the later 2-cell against the
*first* component of the earlier one, which is the pairing the swap produces —
rather than assuming a crossing-free case. The last two clients supply that
hypothesis from the identity tensorator laws, where the crossing cell is
degenerate in one slot.
-/

namespace MathlibExtTest.CubicalGraySwappedCompositionTransport

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open CategoryTheory.Gurski.CubicalTritransformation
open scoped GrayCategoryStruct

universe x w v u

variable {T : Type u} [GrayCategory.{x, w, v} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-! ## The two exported comparisons -/

-- The swapped unit comparison is an equality transport, with no hypothesis.
example {a b c : T} (p : (b ⟶ c) × (a ⟶ b)) :
    IsEqualityTransport (((Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
      (GrayCategory.compPseudofunctor a b c)).mapId p) :=
  graySwappedCompositionMapId_transport p

-- The swapped compositor, from the crossing hypothesis as the library states it.
example {a b c : T} {p q r : (b ⟶ c) × (a ⟶ b)} (α : p ⟶ q) (β : q ⟶ r)
    (hγ : IsEqualityTransport (GrayCategory.tensorator β.2 α.1)) :
    IsEqualityTransport (((Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
      (GrayCategory.compPseudofunctor a b c)).mapComp α β) :=
  graySwappedCompositionMapComp_transport α β hγ

/-! ## The crossing hypothesis is read at the swapped slots -/

-- Written with explicit component pairs, the crossing cell pairs `β`'s second
-- component with `α`'s first one.
example {a b c : T} {g g' g'' : b ⟶ c} {f f' f'' : a ⟶ b}
    (α₁ : g ⟶ g') (α₂ : f ⟶ f') (β₁ : g' ⟶ g'') (β₂ : f' ⟶ f'')
    (hγ : IsEqualityTransport (GrayCategory.tensorator β₂ α₁)) :
    IsEqualityTransport (((Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
      (GrayCategory.compPseudofunctor a b c)).mapComp
        (show ((g, f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g', f') from (α₁, α₂))
        (show ((g', f') : (b ⟶ c) × (a ⟶ b)) ⟶ (g'', f'') from (β₁, β₂))) :=
  graySwappedCompositionMapComp_transport
    (p := (g, f)) (q := (g', f')) (r := (g'', f''))
    (show ((g, f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g', f') from (α₁, α₂))
    (show ((g', f') : (b ⟶ c) × (a ⟶ b)) ⟶ (g'', f'') from (β₁, β₂))
    (show IsEqualityTransport (GrayCategory.tensorator β₂ α₁) from hγ)

/-! ## Crossing-free instances from the identity tensorator laws -/

-- Identity in the first slot of the crossing cell.
example {a b c : T} {g g' g'' : b ⟶ c} {f : a ⟶ b}
    (α₁ : g ⟶ g') (β₁ : g' ⟶ g'') :
    IsEqualityTransport (((Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
      (GrayCategory.compPseudofunctor a b c)).mapComp
        (show ((g, f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g', f) from (α₁, 𝟙 f))
        (show ((g', f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g'', f) from (β₁, 𝟙 f))) :=
  graySwappedCompositionMapComp_transport
    (p := (g, f)) (q := (g', f)) (r := (g'', f))
    (show ((g, f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g', f) from (α₁, 𝟙 f))
    (show ((g', f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g'', f) from (β₁, 𝟙 f))
    (show IsEqualityTransport (GrayCategory.tensorator (𝟙 f) α₁) from
      grayTensoratorIdLeft_transport f α₁)

-- Identity in the second slot of the crossing cell.
example {a b c : T} {g : b ⟶ c} {f f' f'' : a ⟶ b}
    (α₂ : f ⟶ f') (β₂ : f' ⟶ f'') :
    IsEqualityTransport (((Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
      (GrayCategory.compPseudofunctor a b c)).mapComp
        (show ((g, f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g, f') from (𝟙 g, α₂))
        (show ((g, f') : (b ⟶ c) × (a ⟶ b)) ⟶ (g, f'') from (𝟙 g, β₂))) :=
  graySwappedCompositionMapComp_transport
    (p := (g, f)) (q := (g, f')) (r := (g, f''))
    (show ((g, f) : (b ⟶ c) × (a ⟶ b)) ⟶ (g, f') from (𝟙 g, α₂))
    (show ((g, f') : (b ⟶ c) × (a ⟶ b)) ⟶ (g, f'') from (𝟙 g, β₂))
    (show IsEqualityTransport (GrayCategory.tensorator β₂ (𝟙 g)) from
      grayTensoratorIdRight_transport β₂ g)

/-! ## Exported names -/

#check @CategoryTheory.Gurski.CubicalTritransformation.graySwappedCompositionMapId_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.graySwappedCompositionMapComp_transport

#print axioms CategoryTheory.Gurski.CubicalTritransformation.graySwappedCompositionMapId_transport
#print axioms CategoryTheory.Gurski.CubicalTritransformation.graySwappedCompositionMapComp_transport

end MathlibExtTest.CubicalGraySwappedCompositionTransport
