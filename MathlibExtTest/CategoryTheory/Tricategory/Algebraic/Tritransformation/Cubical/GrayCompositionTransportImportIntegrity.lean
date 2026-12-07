/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Algebraic.Tritransformation.Cubical.GrayCompositionTransport

/-!
# Typed clients for the Gray tensorator and composition equality transports

Every exported theorem of both modules is restated at its own generality — one
Gray category, arbitrary objects, 1-cells and 2-cells, and no hypothesis the
library does not take — and discharged by the library theorem itself. The two
composition statements keep their given crossing-cell hypothesis rather than
assuming it for the fixed-factor cases, which are derived in the library from
the identity tensorator laws.
-/

namespace MathlibExtTest.CubicalGrayCompositionTransport

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open CategoryTheory.Gurski.CubicalTritransformation
open scoped GrayCategoryStruct

universe xT wT vT uT

variable {T : Type uT} [GrayCategory.{xT, wT, vT} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-! ## Identity tensorator cells -/

-- The identity-right tensorator is an equality transport.
example {a b c : T} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    IsEqualityTransport (GrayCategory.tensorator η (𝟙 g)) :=
  grayTensoratorIdRight_transport η g

-- The identity-left tensorator is an equality transport.
example {a b c : T} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    IsEqualityTransport (GrayCategory.tensorator (𝟙 f) η) :=
  grayTensoratorIdLeft_transport f η

-- An equality in the first slot gives an equality transport.
example {a b c : T} {f f' : a ⟶ b} (p : f = f') {g g' : b ⟶ c} (η : g ⟶ g') :
    IsEqualityTransport (GrayCategory.tensorator (eqToHom p) η) :=
  grayTensoratorEqLeft_transport p η

-- An equality in the second slot gives an equality transport.
example {a b c : T} {f f' : a ⟶ b} (η : f ⟶ f') {g g' : b ⟶ c} (p : g = g') :
    IsEqualityTransport (GrayCategory.tensorator η (eqToHom p)) :=
  grayTensoratorEqRight_transport η p

/-! ## Composition pseudofunctor fields -/

-- The composition pseudofunctor's unit comparison is an equality transport.
example {a b c : T} (p : (a ⟶ b) × (b ⟶ c)) :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapId p) :=
  grayCompositionMapId_transport p

-- Its compositor is an equality transport once the crossing cell is one.
example {a b c : T} {p q r : (a ⟶ b) × (b ⟶ c)} (u : p ⟶ q) (v : q ⟶ r)
    (hγ : IsEqualityTransport (GrayCategory.tensorator v.1 u.2)) :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapComp u v) :=
  grayCompositionMapComp_transport u v hγ

-- With the right factor fixed, no crossing hypothesis is needed.
example {a b c : T} {f f' f'' : a ⟶ b} (η : f ⟶ f') (ζ : f' ⟶ f'') (g : b ⟶ c) :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapComp
      (show (f, g) ⟶ (f', g) from (η, 𝟙 g))
      (show (f', g) ⟶ (f'', g) from (ζ, 𝟙 g))) :=
  grayCompositionRightFixedMapComp_transport η ζ g

-- With the left factor fixed, likewise.
example {a b c : T} (f : a ⟶ b) {g g' g'' : b ⟶ c} (η : g ⟶ g') (ζ : g' ⟶ g'') :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapComp
      (show (f, g) ⟶ (f, g') from (𝟙 f, η))
      (show (f, g') ⟶ (f, g'') from (𝟙 f, ζ))) :=
  grayCompositionLeftFixedMapComp_transport f η ζ

/-! ## Exported names -/

#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorIdRight_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorIdLeft_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorEqLeft_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorEqRight_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.grayCompositionMapId_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.grayCompositionMapComp_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.grayCompositionRightFixedMapComp_transport
#check @CategoryTheory.Gurski.CubicalTritransformation.grayCompositionLeftFixedMapComp_transport

#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorIdRight_transport
#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayTensoratorIdLeft_transport
#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayCompositionMapId_transport
#print axioms CategoryTheory.Gurski.CubicalTritransformation.grayCompositionMapComp_transport

end MathlibExtTest.CubicalGrayCompositionTransport
