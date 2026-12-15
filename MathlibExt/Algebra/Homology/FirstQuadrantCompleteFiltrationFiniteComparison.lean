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

The original bounded-coproduct filtration is retained separately in
`HomologicalComplex₂.LegacyCoproduct`, with its original stage objects, maps
and endpoints. No equality between the distinct chosen stage presentations
is postulated; canonical Main definitions remain the primary model.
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
      partialTotalEIntFiltrationι K (a : EInt) := by
  have hmap : K.partialTotalEIntFiltration.map
        (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) =
      CategoryTheory.Functor.nonnegativeIntToTopMap K.partialTotalFunctor
        (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a := by
    simpa only [partialTotalEIntFiltration] using
      CategoryTheory.Functor.nonnegativeEIntExtension_map_to_top
        K.partialTotalFunctor (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a
  have htop : (eqToIso K.partialTotalEIntFiltration_obj_top).hom =
      𝟙 (K.total (ComplexShape.down ℕ)) := rfl
  dsimp only [horizontalCompleteFilteredTotalComplexFiniteIso, partialTotalEIntFiltrationι]
  erw [hmap, htop, Category.comp_id,
    CategoryTheory.Functor.nonnegativeIntToTopMap_of_nonneg _ _ _ a ha,
    K.partialTotalToTotal_app]
  rfl

/-- The same finite-stage chart intertwines the actual bicomplex map. -/
theorem horizontalCompleteFilteredTotalComplexFiniteIso_naturality
    (f : K ⟶ L) (a : ℤ) (ha : 0 ≤ a) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        K.partialTotalHom f a.toNat =
      horizontalCompleteFilteredTotalComplexMapOfBicomplex f (a : EInt) ≫
        (horizontalCompleteFilteredTotalComplexFiniteIso L a ha).hom := by
  apply (cancel_mono (L.partialTotalι a.toNat)).1
  calc
    ((horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        K.partialTotalHom f a.toNat) ≫ L.partialTotalι a.toNat =
      (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        (K.partialTotalι a.toNat ≫ total.map f (ComplexShape.down ℕ)) := by
      rw [Category.assoc, K.partialTotalHom_ι_naturality]
    _ = partialTotalEIntFiltrationι K (a : EInt) ≫
        total.map f (ComplexShape.down ℕ) := by
      rw [← Category.assoc, horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal]
    _ = (horizontalCompleteFilteredTotalComplexMapOfBicomplex f (a : EInt) ≫
        (horizontalCompleteFilteredTotalComplexFiniteIso L a ha).hom) ≫
          L.partialTotalι a.toNat := by
      rw [Category.assoc, horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal,
        horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal]

/-- Finite transitions agree through the existing integer-extension coordinate charts. -/
theorem horizontalCompleteFilteredTotalComplexFiniteIso_transition
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        K.partialTotalMap (Int.toNat_le_toNat hab) =
      K.partialTotalEIntFiltration.map
          (homOfLE (show (a : EInt) ≤ (b : EInt) from WithBotTop.coe_monotone hab)) ≫
        (horizontalCompleteFilteredTotalComplexFiniteIso K b (ha.trans hab)).hom := by
  apply (cancel_mono (K.partialTotalι b.toNat)).1
  calc
    ((horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        K.partialTotalMap (Int.toNat_le_toNat hab)) ≫ K.partialTotalι b.toNat =
        (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
          K.partialTotalι a.toNat := by
      rw [Category.assoc, K.partialTotalMap_comp_partialTotalι]
    _ = partialTotalEIntFiltrationι K (a : EInt) :=
      horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal K a ha
    _ = (K.partialTotalEIntFiltration.map
          (homOfLE (show (a : EInt) ≤ (b : EInt) from WithBotTop.coe_monotone hab)) ≫
          (horizontalCompleteFilteredTotalComplexFiniteIso K b (ha.trans hab)).hom) ≫
          K.partialTotalι b.toNat := by
      rw [Category.assoc, horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal,
        partialTotalEIntFiltration_map_comp_ι]

end HomologicalComplex₂

end

@[expose] public section

open CategoryTheory Limits

noncomputable section


namespace HomologicalComplex₂.LegacyCoproduct

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)}

/-- A nonnegative complete-filtration stage, canonically identified with its
finite natural-number stage. -/
noncomputable def horizontalCompleteFilteredTotalComplexFiniteIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) (a : ℤ) (ha : 0 ≤ a) :
    horizontalCompleteFilteredTotalComplex K (a : EInt) ≅
      horizontalFilteredTotalComplex K a.toNat :=
  eqToIso (horizontalCompleteFilteredTotalComplex_coe_of_nonneg K a ha)

/-- The complete-to-finite stage isomorphism preserves the inclusion into
the total complex. -/
@[reassoc (attr := simp)]
theorem horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) (a : ℤ) (ha : 0 ≤ a) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        horizontalFilteredTotalComplexToTotal K a.toNat =
      horizontalCompleteFilteredTotalToTotal K (a : EInt) := by
  have hmono : horizontalCompleteFilteredTotalMonoOver K (a : EInt) =
      (horizontalTotalFiltration K).toMonoOver.obj a.toNat := by
    simp only [horizontalCompleteFilteredTotalMonoOver, WithBotTop.rec_coe,
      ite_eq_left ha]
  have harrow (S T : MonoOver (K.total (ComplexShape.down ℕ))) (h : S = T) :
      HEq S.arrow T.arrow := by
    cases h
    rfl
  have hstage : HEq (horizontalCompleteFilteredTotalToTotal K (a : EInt))
      ((horizontalTotalFiltration K).ι.app a.toNat) := by
    simpa only [horizontalCompleteFilteredTotalToTotal, Filtration.ι_app,
      MonoOver.arrow] using harrow _ _ hmono
  have hincl : HEq (horizontalCompleteFilteredTotalToTotal K (a : EInt))
      (horizontalFilteredTotalComplexToTotal K a.toNat) :=
    hstage.trans (heq_of_eq (horizontalTotalFiltration_ι_app K a.toNat))
  apply eq_of_heq
  rw [horizontalCompleteFilteredTotalComplexFiniteIso, eqToIso.hom,
    eqToHom_comp_heq_iff]
  exact hincl.symm

/-- The complete-to-finite stage isomorphisms are natural in the
bicomplex. -/
theorem horizontalCompleteFilteredTotalComplexFiniteIso_naturality
    (f : K ⟶ L) (a : ℤ) (ha : 0 ≤ a) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        horizontalFilteredTotalComplexMapOfBicomplex f a.toNat =
      horizontalCompleteFilteredTotalComplexMapOfBicomplex f (a : EInt) ≫
        (horizontalCompleteFilteredTotalComplexFiniteIso L a ha).hom := by
  apply (cancel_mono
    (horizontalFilteredTotalComplexToTotal L a.toNat)).1
  calc
    ((horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
          horizontalFilteredTotalComplexMapOfBicomplex f a.toNat) ≫
        horizontalFilteredTotalComplexToTotal L a.toNat =
      (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        (horizontalFilteredTotalComplexMapOfBicomplex f a.toNat ≫
          horizontalFilteredTotalComplexToTotal L a.toNat) :=
      Category.assoc _ _ _
    _ = (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        (horizontalFilteredTotalComplexToTotal K a.toNat ≫
          total.map f (ComplexShape.down ℕ)) := by
      rw [horizontalFilteredTotalComplexMapOfBicomplex_toTotal]
    _ = ((horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
          horizontalFilteredTotalComplexToTotal K a.toNat) ≫
        total.map f (ComplexShape.down ℕ) :=
      (Category.assoc _ _ _).symm
    _ = horizontalCompleteFilteredTotalToTotal K (a : EInt) ≫
        total.map f (ComplexShape.down ℕ) := by
      rw [horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal]
    _ = horizontalCompleteFilteredTotalComplexMapOfBicomplex f (a : EInt) ≫
        horizontalCompleteFilteredTotalToTotal L (a : EInt) := by
      rw [horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal]
    _ = horizontalCompleteFilteredTotalComplexMapOfBicomplex f (a : EInt) ≫
        ((horizontalCompleteFilteredTotalComplexFiniteIso L a ha).hom ≫
          horizontalFilteredTotalComplexToTotal L a.toNat) := by
      rw [horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal]
    _ = (horizontalCompleteFilteredTotalComplexMapOfBicomplex f (a : EInt) ≫
          (horizontalCompleteFilteredTotalComplexFiniteIso L a ha).hom) ≫
        horizontalFilteredTotalComplexToTotal L a.toNat :=
      (Category.assoc _ _ _).symm

/-- The complete-to-finite stage isomorphisms intertwine transitions between
nonnegative finite indices. -/
theorem horizontalCompleteFilteredTotalComplexFiniteIso_transition
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        horizontalFilteredTotalComplexMap K (Int.toNat_le_toNat hab) =
      horizontalCompleteFilteredTotalMap K
          (WithBotTop.coe_monotone hab) ≫
        (horizontalCompleteFilteredTotalComplexFiniteIso K b
          (ha.trans hab)).hom := by
  apply (cancel_mono
    (horizontalFilteredTotalComplexToTotal K b.toNat)).1
  calc
    ((horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
          horizontalFilteredTotalComplexMap K
            (Int.toNat_le_toNat hab)) ≫
        horizontalFilteredTotalComplexToTotal K b.toNat =
      (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        (horizontalFilteredTotalComplexMap K
            (Int.toNat_le_toNat hab) ≫
          horizontalFilteredTotalComplexToTotal K b.toNat) :=
      Category.assoc _ _ _
    _ = (horizontalCompleteFilteredTotalComplexFiniteIso K a ha).hom ≫
        horizontalFilteredTotalComplexToTotal K a.toNat := by
      rw [horizontalFilteredTotalComplexMap_toTotal]
    _ = horizontalCompleteFilteredTotalToTotal K (a : EInt) :=
      horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal K a ha
    _ = horizontalCompleteFilteredTotalMap K
          (WithBotTop.coe_monotone hab) ≫
        horizontalCompleteFilteredTotalToTotal K (b : EInt) := by
      rw [horizontalCompleteFilteredTotalMap_toTotal]
    _ = horizontalCompleteFilteredTotalMap K
          (WithBotTop.coe_monotone hab) ≫
        ((horizontalCompleteFilteredTotalComplexFiniteIso K b
            (ha.trans hab)).hom ≫
          horizontalFilteredTotalComplexToTotal K b.toNat) := by
      rw [horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal]
    _ = (horizontalCompleteFilteredTotalMap K
            (WithBotTop.coe_monotone hab) ≫
          (horizontalCompleteFilteredTotalComplexFiniteIso K b
            (ha.trans hab)).hom) ≫
        horizontalFilteredTotalComplexToTotal K b.toNat :=
      (Category.assoc _ _ _).symm

end HomologicalComplex₂.LegacyCoproduct

end
