/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainSequentialMilnorHomology

/-!
# Split-data specialization of canonical Milnor naturality

The split-data maps specialize the canonical Roos-epimorphism maps.
Their endpoint, middle and projection characteristics retain the
original limit and quotient morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CategoryTheory.Limits.CochainSequentialMilnorNaturality

open CochainSequentialMilnorHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasCountableProducts (CochainComplex C ℤ) :=
  CochainComplex.countableProducts_cochainComplex

variable (F G : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit F := hasLimit_of_sequential_product_and_kernel F
local instance : HasLimit G := hasLimit_of_sequential_product_and_kernel G
local instance (n : ℤ) : HasLimit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _
local instance (n : ℤ) : HasLimit (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

variable (η : F ⟶ G)

variable
  (sF : ∀ (k : ℕ) (n : ℤ), (F.obj (op k)).X n ⟶ (F.obj (op (k + 1))).X n)
  (hsF : ∀ (k : ℕ) (n : ℤ), sF k n ≫ (F.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)
  (sG : ∀ (k : ℕ) (n : ℤ), (G.obj (op k)).X n ⟶ (G.obj (op (k + 1))).X n)
  (hsG : ∀ (k : ℕ) (n : ℤ), sG k n ≫ (G.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)

/-- The genuine `lim¹` map commutes with the native connecting map into limit-complex homology. -/
@[reassoc]
theorem milnorSequence_left_naturality (n : ℤ) :
    (milnorSequence F sF hsF n).f ≫ HomologicalComplex.homologyMap (limMap η) n =
      sequentialLimOneMap
        (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1))) ≫
          (milnorSequence G sG hsG n).f := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F sF hsF
  letI : Epi (sequentialDifference G) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections G sG hsG
  exact CochainRoosEpiMilnor.leftMap_naturality F G η n

/-- The right Milnor map commutes with the canonical limit of the homology tower map. -/
@[reassoc]
theorem milnorSequence_right_naturality (n : ℤ) :
    HomologicalComplex.homologyMap (limMap η) n ≫ (milnorSequence G sG hsG n).g =
      (milnorSequence F sF hsF n).g ≫
        limMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n)) := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F sF hsF
  letI : Epi (sequentialDifference G) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections G sG hsG
  exact CochainRoosEpiMilnor.rightMap_naturality F G η n

/-- A tower morphism induces the canonical morphism between the two Milnor homology sequences. -/
def milnorSequenceMap (n : ℤ) : milnorSequence F sF hsF n ⟶ milnorSequence G sG hsG n := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F sF hsF
  letI : Epi (sequentialDifference G) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections G sG hsG
  exact CochainRoosEpiMilnor.sequenceMap F G η n

/-- The left component retains the original sequential quotient projection. -/
@[reassoc]
theorem milnorSequenceMap_left_quotient (n : ℤ) :
    sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) ≫
        (milnorSequenceMap F G η sF hsF sG hsG n).τ₁ =
      sequentialProductMap
        (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1))) ≫
          sequentialLimOneπ (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F sF hsF
  letI : Epi (sequentialDifference G) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections G sG hsG
  exact CochainRoosEpiMilnor.sequenceMap_left_quotient F G η n

/-- The middle component is homology of the original map between the limit complexes. -/
theorem milnorSequenceMap_middle (n : ℤ) :
    (milnorSequenceMap F G η sF hsF sG hsG n).τ₂ =
      HomologicalComplex.homologyMap (limMap η) n := rfl

/-- Every right component projection is induced by the original tower morphism. -/
@[reassoc]
theorem milnorSequenceMap_right_projection (n : ℤ) (k : ℕ) :
    (milnorSequenceMap F G η sF hsF sG hsG n).τ₃ ≫
        limit.π (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k) =
      limit.π (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k) ≫
        HomologicalComplex.homologyMap (η.app (op k)) n := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F sF hsF
  letI : Epi (sequentialDifference G) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections G sG hsG
  exact CochainRoosEpiMilnor.sequenceMap_right_projection F G η n k

end CategoryTheory.Limits.CochainSequentialMilnorNaturality
