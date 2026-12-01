/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationFunctor

/-!
# Finite coordinates of the canonical completed filtration

A nonnegative integer cut of the canonical EInt extension is the corresponding partial
total through the existing integer-extension chart. That chart intertwines maps to the
full total, bicomplex maps and finite transitions. All category universes and preadditive
finite-coproduct hypotheses of the original comparisons remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The existing nonnegative-integer chart from the canonical EInt stage to its partial total. -/
noncomputable def horizontalCompleteFilteredTotalComplexFiniteIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (a : ℤ) (ha : 0 ≤ a) :
    K.partialTotalEIntFiltration.obj (a : EInt) ≅ K.partialTotal a.toNat :=
  CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha

/-- The finite chart preserves the actual stage inclusion into the full total. -/
@[reassoc (attr := simp)]
theorem horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (a : ℤ) (ha : 0 ≤ a) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫ K.partialTotalι a.toNat =
      horizontalCompleteFilteredTotalToTotal K (a : EInt) := by
  change (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).hom ≫
      K.partialTotalToTotal.app a.toNat =
    CategoryTheory.Functor.nonnegativeIntToTopMap K.partialTotalFunctor
      (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a
  exact (CategoryTheory.Functor.nonnegativeIntToTopMap_of_nonneg _ _ _ a ha).symm

/-- The same finite-stage chart intertwines the actual bicomplex map. -/
theorem horizontalCompleteFilteredTotalComplexFiniteIso_naturality
    (f : K ⟶ L) (a : ℤ) (ha : 0 ≤ a) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        K.partialTotalHom f a.toNat =
      horizontalCompleteFilteredTotalComplexMapOfBicomplex f (a : EInt) ≫
        (horizontalCompleteFilteredTotalComplexFiniteIso L a ha).hom := by
  dsimp only [horizontalCompleteFilteredTotalComplexMapOfBicomplex,
    horizontalCompleteFilteredTotalComplexMapOfBicomplexData]
  simp only [WithBotTop.rec_coe, dif_pos ha, horizontalCompleteFilteredTotalComplexFiniteIso,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Finite transitions agree through the existing integer-extension coordinate charts. -/
theorem horizontalCompleteFilteredTotalComplexFiniteIso_transition
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        K.partialTotalMap (Int.toNat_le_toNat hab) =
      K.partialTotalEIntFiltration.map
          (homOfLE (show (a : EInt) ≤ (b : EInt) from WithBotTop.coe_monotone hab)) ≫
        (horizontalCompleteFilteredTotalComplexFiniteIso K b (ha.trans hab)).hom := by
  apply (cancel_epi (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).inv).1
  have hm := CategoryTheory.Functor.nonnegativeIntObjIso_inv_comp_nonnegativeIntMap
    K.partialTotalFunctor hab ha
  change (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv ≫
      ((CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).hom ≫
        K.partialTotalMap (Int.toNat_le_toNat hab)) =
    (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv ≫
      (CategoryTheory.Functor.nonnegativeIntMap K.partialTotalFunctor hab ≫
        (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor b
          (ha.trans hab)).hom)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun f => f ≫
      (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor b (ha.trans hab)).hom)
      hm.symm

end HomologicalComplex₂

end
