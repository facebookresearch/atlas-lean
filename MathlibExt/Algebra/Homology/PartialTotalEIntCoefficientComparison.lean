/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltration

/-!
# Coefficient comparison of the canonical completed partial totals

The finite partial-total coefficient maps extend to the existing EInt
diagram. At bottom and negative cuts the comparison is the unique map
between zero objects, at nonnegative finite cuts it uses the native finite
charts, and at top it is the canonical total coefficient comparison.

Every transition and every inclusion into the total commutes. The same
additive finite-coproduct preservation which earns the finite isomorphisms
earns the completed natural isomorphism; no exactness hypothesis is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasFiniteCoproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasFiniteCoproducts D]
  (Φ : C ⥤ D) [Φ.Additive]

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
local instance : HasFiniteBiproducts D := HasFiniteBiproducts.of_hasFiniteCoproducts

variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The canonical coefficient comparison at an arbitrary completed cut. -/
def partialTotalEIntCoefficientComparison (i : EInt) :
    (mapBicomplex Φ K).partialTotalEIntFiltration.obj i ⟶
      (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (K.partialTotalEIntFiltration.obj i) := by
  induction i using WithBotTop.rec with
  | bot => exact 0
  | coe a =>
    exact if ha : 0 ≤ a then
      (CategoryTheory.Functor.nonnegativeIntObjIso (mapBicomplex Φ K).partialTotalFunctor a ha).hom ≫
        partialTotalCoefficientComparison Φ K a.toNat ≫
          (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
            (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv
    else 0
  | top => exact totalCoefficientComparison Φ (ComplexShape.down ℕ) K

@[simp]
theorem partialTotalEIntCoefficientComparison_bot :
    partialTotalEIntCoefficientComparison Φ K ⊥ = 0 := rfl

@[simp]
theorem partialTotalEIntCoefficientComparison_top :
    partialTotalEIntCoefficientComparison Φ K ⊤ =
      totalCoefficientComparison Φ (ComplexShape.down ℕ) K := rfl

/-- The finite coefficient comparison uses both actual integer-cut charts. -/
theorem partialTotalEIntCoefficientComparison_coe_of_nonneg (a : ℤ) (ha : 0 ≤ a) :
    partialTotalEIntCoefficientComparison Φ K (a : EInt) =
      (CategoryTheory.Functor.nonnegativeIntObjIso (mapBicomplex Φ K).partialTotalFunctor a ha).hom ≫
        partialTotalCoefficientComparison Φ K a.toNat ≫
          (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
            (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv := by
  rw [partialTotalEIntCoefficientComparison, dif_pos ha]

/-- At a negative finite cut the comparison is the unique zero map. -/
@[simp]
theorem partialTotalEIntCoefficientComparison_coe_of_neg (a : ℤ) (ha : a < 0) :
    partialTotalEIntCoefficientComparison Φ K (a : EInt) = 0 := by
  rw [partialTotalEIntCoefficientComparison, dif_neg (by omega)]

/-- The comparison followed by the mapped source chart is the native finite
comparison preceded by the target chart. -/
@[reassoc]
theorem partialTotalEIntCoefficientComparison_chart (a : ℤ) (ha : 0 ≤ a) :
    partialTotalEIntCoefficientComparison Φ K (a : EInt) ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).hom =
      (CategoryTheory.Functor.nonnegativeIntObjIso (mapBicomplex Φ K).partialTotalFunctor a ha).hom ≫
        partialTotalCoefficientComparison Φ K a.toNat := by
  rw [partialTotalEIntCoefficientComparison_coe_of_nonneg Φ K a ha]
  simp only [Category.assoc,
    ← (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp,
    Iso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- The actual completed transition expressed in its two finite charts. -/
theorem partialTotalEIntChart_inv_transition (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv ≫
        K.partialTotalEIntFiltration.map
          (homOfLE (show (a : EInt) ≤ (b : EInt) from WithBotTop.coe_monotone hab)) ≫
        (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor b (ha.trans hab)).hom =
      K.partialTotalMap (Int.toNat_le_toNat hab) := by
  have h := CategoryTheory.Functor.nonnegativeIntExtension_map_comp_objIso_hom
    K.partialTotalFunctor hab ha
  change (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv ≫
      (CategoryTheory.Functor.nonnegativeIntExtension K.partialTotalFunctor).map
        (homOfLE hab) ≫
      (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor b (ha.trans hab)).hom =
    K.partialTotalFunctor.map (homOfLE (Int.toNat_le_toNat hab))
  rw [h]
  simp only [Iso.inv_hom_id_assoc]

/-- At a nonnegative finite cut the native map to top is the finite-chart
map followed by the original partial-total inclusion. -/
theorem partialTotalEInt_map_toTop_of_nonneg (a : ℤ) (ha : 0 ≤ a) :
    K.partialTotalEIntFiltration.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) =
      (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).hom ≫
        K.partialTotalι a.toNat := by
  change CategoryTheory.Functor.nonnegativeIntToTopMap K.partialTotalFunctor
      (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a = _
  rw [CategoryTheory.Functor.nonnegativeIntToTopMap_of_nonneg
    K.partialTotalFunctor (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a ha]
  rfl

/-- Completed coefficient comparison is natural between two nonnegative cuts. -/
theorem partialTotalEIntCoefficientComparison_finite_transition
    (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (mapBicomplex Φ K).partialTotalEIntFiltration.map
        (homOfLE (show (a : EInt) ≤ (b : EInt) from WithBotTop.coe_monotone hab)) ≫
        partialTotalEIntCoefficientComparison Φ K (b : EInt) =
      partialTotalEIntCoefficientComparison Φ K (a : EInt) ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (K.partialTotalEIntFiltration.map
            (homOfLE (show (a : EInt) ≤ (b : EInt) from WithBotTop.coe_monotone hab))) := by
  let eB := CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor b (ha.trans hab)
  apply (cancel_mono ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map eB.hom)).1
  rw [partialTotalEIntCoefficientComparison_coe_of_nonneg Φ K a ha,
    partialTotalEIntCoefficientComparison_coe_of_nonneg Φ K b (ha.trans hab)]
  simp only [Category.assoc,
    ← (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp,
    Iso.inv_hom_id, Functor.map_id, Category.comp_id]
  rw [partialTotalEIntChart_inv_transition K a b ha hab]
  have h := (CategoryTheory.Functor.nonnegativeIntExtension_map_comp_objIso_hom
    (mapBicomplex Φ K).partialTotalFunctor hab ha).symm
  rw [← Category.assoc, ← h, Category.assoc,
    partialTotalCoefficientComparison_transition Φ K (Int.toNat_le_toNat hab)]

/-- The completed comparison commutes with a map from a finite nonnegative
cut to top, using the actual partial-total and total comparisons. -/
theorem partialTotalEIntCoefficientComparison_finite_toTop (a : ℤ) (ha : 0 ≤ a) :
    (mapBicomplex Φ K).partialTotalEIntFiltration.map
        (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) ≫
        totalCoefficientComparison Φ (ComplexShape.down ℕ) K =
      partialTotalEIntCoefficientComparison Φ K (a : EInt) ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (K.partialTotalEIntFiltration.map
            (homOfLE (show (a : EInt) ≤ ⊤ from le_top))) := by
  rw [partialTotalEInt_map_toTop_of_nonneg (mapBicomplex Φ K) a ha,
    partialTotalEInt_map_toTop_of_nonneg K a ha,
    partialTotalEIntCoefficientComparison_coe_of_nonneg Φ K a ha]
  rw [(Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp]
  simp only [Category.assoc,
    ← (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp,
    Iso.inv_hom_id_assoc, Functor.map_id, Category.id_comp]
  rw [partialTotalCoefficientComparison_toTotal Φ K a.toNat]

/-- The completed comparison respects every actual EInt transition. -/
theorem partialTotalEIntCoefficientComparison_naturality
    {i j : EInt} (f : i ⟶ j) :
    (mapBicomplex Φ K).partialTotalEIntFiltration.map f ≫
        partialTotalEIntCoefficientComparison Φ K j =
      partialTotalEIntCoefficientComparison Φ K i ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (K.partialTotalEIntFiltration.map f) := by
  have hij : i ≤ j := leOfHom f
  induction i using WithBotTop.rec with
  | bot =>
    exact (show IsZero ((mapBicomplex Φ K).partialTotalEIntFiltration.obj ⊥) from
      isZero_zero _).eq_of_src _ _
  | coe a =>
    by_cases ha : 0 ≤ a
    · induction j using WithBotTop.rec with
      | bot => simp at hij
      | coe b =>
        have hab : a ≤ b := by simpa using hij
        have hf : f = homOfLE (show (a : EInt) ≤ (b : EInt) from
            WithBotTop.coe_monotone hab) := Subsingleton.elim _ _
        rw [hf]
        exact partialTotalEIntCoefficientComparison_finite_transition Φ K a b ha hab
      | top =>
        have hf : f = homOfLE (show (a : EInt) ≤ ⊤ from le_top) := Subsingleton.elim _ _
        rw [hf, partialTotalEIntCoefficientComparison_top]
        exact partialTotalEIntCoefficientComparison_finite_toTop Φ K a ha
    · exact (CategoryTheory.Functor.isZero_nonnegativeIntObj_of_neg
        (mapBicomplex Φ K).partialTotalFunctor a (by omega)).eq_of_src _ _
  | top =>
    obtain rfl : j = ⊤ := top_unique hij
    obtain rfl : f = 𝟙 (⊤ : EInt) := Subsingleton.elim _ _
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]

/-- Coefficient comparison of the canonical EInt diagrams, without an
outcome-isomorphism premise or an exactness assumption. -/
def partialTotalEIntCoefficientNatTrans :
    (mapBicomplex Φ K).partialTotalEIntFiltration ⟶
      K.partialTotalEIntFiltration ⋙ Φ.mapHomologicalComplex (ComplexShape.down ℕ) where
  app i := partialTotalEIntCoefficientComparison Φ K i
  naturality f := partialTotalEIntCoefficientComparison_naturality Φ K f

@[simp]
theorem partialTotalEIntCoefficientNatTrans_app (i : EInt) :
    (partialTotalEIntCoefficientNatTrans Φ K).app i =
      partialTotalEIntCoefficientComparison Φ K i := rfl

/-- Every completed comparison is an isomorphism. Finite coproduct
preservation is earned from additivity; zero cuts use actual zero objects. -/
instance isIso_partialTotalEIntCoefficientComparison (i : EInt) :
    IsIso (partialTotalEIntCoefficientComparison Φ K i) := by
  induction i using WithBotTop.rec with
  | bot =>
    apply IsZero.isIso
    · exact isZero_zero _
    · exact (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map_isZero (isZero_zero _)
  | coe a =>
    by_cases ha : 0 ≤ a
    · rw [partialTotalEIntCoefficientComparison_coe_of_nonneg Φ K a ha]
      infer_instance
    · apply IsZero.isIso
      · exact CategoryTheory.Functor.isZero_nonnegativeIntObj_of_neg
          (mapBicomplex Φ K).partialTotalFunctor a (by omega)
      · exact (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map_isZero
          (CategoryTheory.Functor.isZero_nonnegativeIntObj_of_neg K.partialTotalFunctor
            a (by omega))
  | top =>
    rw [partialTotalEIntCoefficientComparison_top]
    infer_instance

/-- The canonical completed coefficient natural isomorphism. Its inverse
is exactly the previously constructed comparison natural transformation. -/
def partialTotalEIntCoefficientNatIso :
    K.partialTotalEIntFiltration ⋙ Φ.mapHomologicalComplex (ComplexShape.down ℕ) ≅
      (mapBicomplex Φ K).partialTotalEIntFiltration :=
  (asIso (partialTotalEIntCoefficientNatTrans Φ K)).symm

@[simp]
theorem partialTotalEIntCoefficientNatIso_inv :
    (partialTotalEIntCoefficientNatIso Φ K).inv =
      partialTotalEIntCoefficientNatTrans Φ K := rfl

/-- The EInt comparison preserves the actual inclusion into the full total. -/
@[reassoc]
theorem partialTotalEIntCoefficientComparison_toTotal (i : EInt) :
    partialTotalEIntFiltrationι (mapBicomplex Φ K) i ≫
        totalCoefficientComparison Φ (ComplexShape.down ℕ) K =
      partialTotalEIntCoefficientComparison Φ K i ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (partialTotalEIntFiltrationι K i) := by
  have h := partialTotalEIntCoefficientComparison_naturality Φ K
    (homOfLE (show i ≤ ⊤ from le_top))
  have hC : (eqToIso K.partialTotalEIntFiltration_obj_top).hom =
      𝟙 (K.total (ComplexShape.down ℕ)) := rfl
  have hD : (eqToIso (mapBicomplex Φ K).partialTotalEIntFiltration_obj_top).hom =
      𝟙 ((mapBicomplex Φ K).total (ComplexShape.down ℕ)) := rfl
  simpa only [partialTotalEIntFiltrationι, hC, hD, Category.comp_id,
    partialTotalEIntCoefficientComparison_top] using h

/-- A retained original cell included into its canonical nonnegative EInt stage. -/
def partialTotalEIntComponent (a : ℤ) (ha : 0 ≤ a)
    (i : Fin (a.toNat + 1)) (q n : ℕ) (hn : i.1 + q = n) :
    (K.X i.1).X q ⟶ (K.partialTotalEIntFiltration.obj (a : EInt)).X n :=
  K.partialTotalComponent a.toNat i q n hn ≫
    (CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv.f n

/-- Completed coefficient comparison preserves each original retained cell. -/
@[reassoc]
theorem partialTotalEIntCoefficientComparison_cell (a : ℤ) (ha : 0 ≤ a)
    (i : Fin (a.toNat + 1)) (q n : ℕ) (hn : i.1 + q = n) :
    partialTotalEIntComponent (mapBicomplex Φ K) a ha i q n hn ≫
        (partialTotalEIntCoefficientComparison Φ K (a : EInt)).f n =
      Φ.map (partialTotalEIntComponent K a ha i q n hn) := by
  rw [partialTotalEIntCoefficientComparison_coe_of_nonneg Φ K a ha]
  let e := (HomologicalComplex.eval D (ComplexShape.down ℕ) n).mapIso
    (CategoryTheory.Functor.nonnegativeIntObjIso (mapBicomplex Φ K).partialTotalFunctor a ha)
  change ((mapBicomplex Φ K).partialTotalComponent a.toNat i q n hn ≫ e.inv) ≫
      e.hom ≫ (partialTotalCoefficientComparison Φ K a.toNat).f n ≫
        Φ.map ((CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha).inv.f n) = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, partialTotalCoefficientComparison_cell, ← Φ.map_comp]
  all_goals rfl

end HomologicalComplex₂
