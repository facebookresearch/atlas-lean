/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IsoHomOperations

/-!
# Proper independent-universe clients with genuinely changed whole Hom objects
-/

noncomputable section
universe u v w
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped MonoidalCategory

namespace MathlibExtTest.IsoHomIndependentUniverses
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  {I : Type w} (F : I → C)

/-- The proper Hom objects are actual unit tensors of the full original internal Homs. -/
def unitHomObject (i j : I) : C := 𝟙_ C ⊗ (ihom (F i)).obj (F j)

/-- The proper whole Hom comparison is the actual left unitor, with independent object/Hom/index universes. -/
def unitHomComparison (i j : I) : unitHomObject F i j ≅ (ihom (F i)).obj (F j) :=
  λ_ ((ihom (F i)).obj (F j))

/-- The actual generic production API gives identity on the genuinely changed Hom objects. -/
def unitHomIdentity (i : I) : 𝟙_ C ⟶ unitHomObject F i i :=
  IsoHomOperations.identity F (unitHomObject F) (unitHomComparison F) i

/-- The actual generic production API gives composition on those SAME changed Hom objects. -/
def unitHomComposition (i j k : I) : unitHomObject F i j ⊗ unitHomObject F j k ⟶ unitHomObject F i k :=
  IsoHomOperations.composition F (unitHomObject F) (unitHomComparison F) i j k

/-- The actual unit law is checked without equating the index, category object or category Hom universe. -/
theorem unitHomLeftUnit (i j : I) :
    (λ_ (unitHomObject F i j)).inv ≫ unitHomIdentity F i ▷ unitHomObject F i j ≫
        unitHomComposition F i i j = 𝟙 (unitHomObject F i j) :=
  IsoHomOperations.identity_composition F (unitHomObject F) (unitHomComparison F) i j

/-- The actual associativity law retains all four indices and all SAME changed Hom objects. -/
theorem unitHomAssociativity (i j k l : I) :
    (α_ (unitHomObject F i j) (unitHomObject F j k) (unitHomObject F k l)).inv ≫
        unitHomComposition F i j k ▷ unitHomObject F k l ≫ unitHomComposition F i k l =
      unitHomObject F i j ◁ unitHomComposition F j k l ≫ unitHomComposition F i j l :=
  IsoHomOperations.composition_associativity F (unitHomObject F) (unitHomComparison F) i j k l

end MathlibExtTest.IsoHomIndependentUniverses
