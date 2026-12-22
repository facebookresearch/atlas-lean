/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainRoosEpiMilnorCore
public import MathlibExt.Algebra.Homology.CochainSequentialMilnorNaturality

/-!
# Compatibility of canonical and split-data Milnor interfaces

The split-data sequence and morphism specialize the canonical Roos-epi
interface. The comparison is the identity on every object and preserves
the canonical endpoint maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CategoryTheory.Limits.CochainRoosEpiMilnor

open CochainSequentialMilnorHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasCountableProducts (CochainComplex C ℤ) :=
  CochainComplex.countableProducts_cochainComplex

variable (F : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit F := hasLimit_of_sequential_product_and_kernel F
local instance (n : ℤ) : HasLimit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

variable [Epi (sequentialDifference F)]

/-- On a degreewise split tower the canonical left map is the existing Milnor left map. -/
theorem leftMap_eq_split
    (s : ∀ (k : ℕ) (n : ℤ), (F.obj (op k)).X n ⟶ (F.obj (op (k + 1))).X n)
    (hs : ∀ (k : ℕ) (n : ℤ), s k n ≫ (F.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)
    (n : ℤ) : leftMap F n = (milnorSequence F s hs n).f := rfl

/-- The canonical limit comparison is the existing right Milnor map on split towers. -/
theorem rightMap_eq_split
    (s : ∀ (k : ℕ) (n : ℤ), (F.obj (op k)).X n ⟶ (F.obj (op (k + 1))).X n)
    (hs : ∀ (k : ℕ) (n : ℤ), s k n ≫ (F.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)
    (n : ℤ) : rightMap F n = (milnorSequence F s hs n).g := rfl

/-- The canonical sequence extends the split construction with identity endpoint comparisons. -/
def splitComparison
    (s : ∀ (k : ℕ) (n : ℤ), (F.obj (op k)).X n ⟶ (F.obj (op (k + 1))).X n)
    (hs : ∀ (k : ℕ) (n : ℤ), s k n ≫ (F.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)
    (n : ℤ) : sequence F n ≅ milnorSequence F s hs n := Iso.refl _

variable (G : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit G := hasLimit_of_sequential_product_and_kernel G
local instance (n : ℤ) : HasLimit (G ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

variable [Epi (sequentialDifference G)] (η : F ⟶ G)

/-- The canonical morphism agrees with the split-data morphism under the identity comparisons. -/
theorem sequenceMap_splitComparison
    (sF : ∀ (k : ℕ) (n : ℤ), (F.obj (op k)).X n ⟶ (F.obj (op (k + 1))).X n)
    (hsF : ∀ (k : ℕ) (n : ℤ), sF k n ≫ (F.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)
    (sG : ∀ (k : ℕ) (n : ℤ), (G.obj (op k)).X n ⟶ (G.obj (op (k + 1))).X n)
    (hsG : ∀ (k : ℕ) (n : ℤ), sG k n ≫ (G.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)
    (n : ℤ) :
    sequenceMap F G η n ≫ (splitComparison G sG hsG n).hom =
      (splitComparison F sF hsF n).hom ≫
        CochainSequentialMilnorNaturality.milnorSequenceMap F G η sF hsF sG hsG n := by
  ext
  · change sequentialLimOneMap
        (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1))) ≫ (𝟙 _) =
      (𝟙 _) ≫ sequentialLimOneMap
        (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)))
    simp only [Category.comp_id, Category.id_comp]
  · change HomologicalComplex.homologyMap (limMap η) n ≫ (𝟙 _) =
      (𝟙 _) ≫ HomologicalComplex.homologyMap (limMap η) n
    simp only [Category.comp_id, Category.id_comp]
  · change limMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n)) ≫ (𝟙 _) =
      (𝟙 _) ≫ limMap (whiskerRight η (HomologicalComplex.homologyFunctor C (.up ℤ) n))
    simp only [Category.comp_id, Category.id_comp]

end CategoryTheory.Limits.CochainRoosEpiMilnor
