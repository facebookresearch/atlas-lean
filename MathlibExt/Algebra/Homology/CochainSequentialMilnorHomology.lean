/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainRoosEpiMilnorCore

/-!
# Split-data specialization of the canonical Milnor homology sequence

Degreewise sections prove that the actual cochain Roos difference is
epic. The resulting sequence and its projection and connecting maps
specialize the canonical Roos-epimorphism interface.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CategoryTheory.Limits.CochainSequentialMilnorHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasCountableProducts (CochainComplex C ℤ) :=
  CochainComplex.countableProducts_cochainComplex

variable (F : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit F := hasLimit_of_sequential_product_and_kernel F
local instance (n : ℤ) : HasLimit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

variable
  (s : ∀ (k : ℕ) (n : ℤ), (F.obj (op k)).X n ⟶ (F.obj (op (k + 1))).X n)
  (hs : ∀ (k : ℕ) (n : ℤ), s k n ≫ (F.map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _)

include s hs in
/-- The Milnor sequence keeps the sequential `lim¹` and `lim` endpoints. -/
def milnorSequence (n : ℤ) : ShortComplex C := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F s hs
  exact CochainRoosEpiMilnor.sequence F n

/-- The Milnor sequence is short exact; its preceding obstruction is not discarded. -/
theorem milnorSequence_shortExact (n : ℤ) : (milnorSequence F s hs n).ShortExact := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F s hs
  exact CochainRoosEpiMilnor.sequence_shortExact F n

/-- The right Milnor map retains the product of the actual limit-cone homology maps. -/
@[reassoc]
theorem milnorSequence_toProduct (n : ℤ) :
    (milnorSequence F s hs n).g ≫
        sequentialLimitToProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) =
      HomologicalComplex.homologyMap (sequentialLimitToProduct F) n ≫
        (productHomologyIso F n).hom := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F s hs
  exact CochainRoosEpiMilnor.rightMap_toProduct F n

/-- Every right Milnor projection is homology of the original limit projection. -/
@[reassoc]
theorem milnorSequence_projection (n : ℤ) (k : ℕ) :
    (milnorSequence F s hs n).g ≫
        limit.π (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) (op k) =
      HomologicalComplex.homologyMap (limit.π F (op k)) n := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F s hs
  exact CochainRoosEpiMilnor.rightMap_projection F n k

/-- The left Milnor map is the native connecting morphism after the original quotient. -/
@[reassoc]
theorem milnorSequence_connecting (n : ℤ) :
    sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) (n - 1)) ≫
        (milnorSequence F s hs n).f =
      (productHomologyIso F (n - 1)).inv ≫
        (show (sequentialLimitShortComplex F).ShortExact from by
          letI : Epi (sequentialDifference F) :=
            CochainComplex.sequentialDifference_epi_of_degreewise_sections F s hs
          exact CochainRoosEpiMilnor.roosShortExact F).
          δ (n - 1) n (by change n - 1 + 1 = n; omega) := by
  letI : Epi (sequentialDifference F) :=
    CochainComplex.sequentialDifference_epi_of_degreewise_sections F s hs
  exact CochainRoosEpiMilnor.leftMap_connecting F n

end CategoryTheory.Limits.CochainSequentialMilnorHomology
