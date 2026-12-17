/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorConstantCoefficient
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Tactic

/-!
# An original integer Milnor model with a non-epic coefficient

Use the actual integer group in degree zero and its constant cochain
tower. Doubling the identity coefficient functor gives a genuine
canonical Milnor sequence map on the original single-complex point.
The native original homology chart reads its middle map as doubling on
the integers. It sends one to two and is not epic; the identity coefficient
retains the original identity map. No model or homology result is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite HomologicalComplex

namespace SequentialCochainMilnorIntegerCoefficient

abbrev C := AddCommGrpCat.{0}
abbrev Z : C := AddCommGrpCat.of ℤ
abbrev K : CochainComplex C ℤ := (single C (ComplexShape.up ℤ) 0).obj Z
abbrev F : C ⥤ C := 𝟭 C

/-- The original integer single complex is the actual common constant model. -/
abbrev originalSequence : ShortComplex C := sequentialCochainMilnorConstantCoefficient K F 0

/-- The original modeled integer Milnor sequence is genuinely short exact. -/
theorem originalSequence_shortExact : originalSequence.ShortExact :=
  sequentialCochainMilnorConstantCoefficient_shortExact K F 0

/-- Doubling is an actual transformation of the original additive coefficient functor. -/
def doubleCoefficient : F ⟶ F := 𝟙 F + 𝟙 F

/-- The coefficient transformation acts on the actual original Milnor sequence. -/
def doubleSequenceMap : originalSequence ⟶ originalSequence :=
  sequentialCochainMilnorConstantCoefficientMap K doubleCoefficient 0

/-- The actual common-model middle component is twice its original identity morphism. -/
theorem doubleSequenceMap_middle : doubleSequenceMap.τ₂ =
    𝟙 originalSequence.X₂ + 𝟙 originalSequence.X₂ := by
  rw [doubleSequenceMap, sequentialCochainMilnorConstantCoefficientMap_τ₂]
  have h : (NatTrans.mapHomologicalComplex doubleCoefficient (ComplexShape.up ℤ)).app K =
      (𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) + 𝟙 _ := by
    ext i
    rfl
  rw [h, homologyMap_add]
  simp only [homologyMap_id]

/-- Native identity prolongation and single homology compute the original integer middle chart. -/
def originalMiddleIso : originalSequence.X₂ ≅ Z :=
  (homologyFunctor C (ComplexShape.up ℤ) 0).mapIso
      ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).app K) ≪≫
    singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Z

/-- The actual original coefficient map, read in the native integer chart. -/
def integerMap : Z ⟶ Z := originalMiddleIso.inv ≫ doubleSequenceMap.τ₂ ≫ originalMiddleIso.hom

/-- The original middle chart identifies the actual sequence map with integer doubling. -/
theorem integerMap_eq_double : integerMap = 𝟙 Z + 𝟙 Z := by
  rw [integerMap, doubleSequenceMap_middle]
  simp only [CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp,
    Category.comp_id, Category.id_comp, Iso.inv_hom_id]

/-- The nonzero original integer class one maps to the nonzero class two. -/
theorem integerMap_one : integerMap (1 : ℤ) = 2 := by
  rw [integerMap_eq_double]
  rfl

/-- The actual coefficient map is not epic, since its original integer image misses one. -/
theorem integerMap_not_epi : ¬ Epi integerMap := by
  intro h
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective integerMap).1 h (1 : ℤ)
  rw [integerMap_eq_double] at hz
  change z + z = 1 at hz
  omega

/-- The same non-epimorphism holds on the actual original Milnor middle object. -/
theorem doubleSequenceMap_middle_not_epi : ¬ Epi doubleSequenceMap.τ₂ := by
  intro h
  letI : Epi doubleSequenceMap.τ₂ := h
  have h' : Epi (originalMiddleIso.inv ≫ doubleSequenceMap.τ₂ ≫ originalMiddleIso.hom) :=
    inferInstance
  exact integerMap_not_epi h'

/-- The actual original model projection preserves the original coefficient square. -/
theorem doubleSequenceMap_right :
    doubleSequenceMap.τ₂ ≫ originalSequence.g = originalSequence.g ≫ doubleSequenceMap.τ₃ :=
  doubleSequenceMap.comm₂₃

/-- The original identity coefficient gives the actual identity sequence map. -/
theorem identitySequenceMap :
    sequentialCochainMilnorConstantCoefficientMap K (𝟙 F) 0 = 𝟙 originalSequence := by
  exact sequentialCochainMilnorCommonCoefficientMap_id _ _ _ _ _ _

example : originalSequence.ShortExact := originalSequence_shortExact
example : integerMap (1 : ℤ) = 2 := integerMap_one
example : ¬ Epi integerMap := integerMap_not_epi
example : ¬ Epi doubleSequenceMap.τ₂ := doubleSequenceMap_middle_not_epi

end SequentialCochainMilnorIntegerCoefficient
