/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontStages

/-!
# Nested fronts form an actual cellular subcomplex

The chosen smaller completed history sits inside the chosen larger completed
history on the same order. The stage embeddings are induced by the original
raw occurrence embeddings and keep the original successor-stage cell maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace HomotopicalAlgebra.CellularNestedRawFrontSubcomplex

open CellularNestedRawFrontComparison (T smallFront largeFront smallPoint a)
open CellularNestedRawFrontStages
open RawCellularSubcomplexFrontComplex (completionCocone)
open EffectiveCellularSubcomplexContainment
  (SupportLE stageCell_original ambientStageCell_transport)

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

abbrev rawSmallEquiv (j : O) (hj : ¬ IsMax j) :=
  RawCellularSubcomplexFrontStages.rawEquiv d t.complex (T d hCell c s t hst)
    hCell.effectiveCofibrations k j hj

abbrev rawLargeEquiv (j : O) (hj : ¬ IsMax j) :=
  RawCellularSubcomplexFrontStages.rawEquiv d c s hCell.effectiveCofibrations k j hj

/-- Map the exact smaller complement indices to the original larger complement. -/
def rawStageEmbedding (j : O) (hj : ¬ IsMax j) :
    {x : (t.complex.attachCells j hj).ι //
      ¬ ∃ b, (T d hCell c s t hst).cellIndex j hj b = x} ↪
    {x : (c.attachCells j hj).ι // ¬ ∃ b, s.cellIndex j hj b = x} where
  toFun x := ⟨t.cellIndex j hj x.1, by
    rintro ⟨b, hb⟩
    apply x.2
    refine ⟨b, (t.cellIndex j hj).injective ?_⟩
    exact (stageCell_original d c s t hst j hj b).trans hb⟩
  inj' _ _ h := Subtype.ext ((t.cellIndex j hj).injective (congrArg Subtype.val h))

/-- The successor embedding keeps the original stage and the exact ambient index. -/
def stageIndex (j : O) (hj : ¬ IsMax j) :
    ((smallFront d hCell c s t hst k).attachCells j hj).ι ↪
      ((largeFront d hCell c s k).attachCells j hj).ι :=
  ((rawSmallEquiv d hCell c s t hst k j hj).toEmbedding.trans
    (rawStageEmbedding d hCell c s t hst j hj)).trans
      (rawLargeEquiv d hCell c s k j hj).symm.toEmbedding

/-- The larger front occurrence reads back the same original ambient occurrence. -/
theorem stageIndex_raw (j : O) (hj : ¬ IsMax j)
    (x : ((smallFront d hCell c s t hst k).attachCells j hj).ι) :
    RawCellularSubcomplexFrontStages.rawEmbedding d c s hCell.effectiveCofibrations k j hj
      (stageIndex d hCell c s t hst k j hj x) =
    t.cellIndex j hj (rawSmallEquiv d hCell c s t hst k j hj x).1 :=
  RawCellularSubcomplexFrontStages.rawEquiv_symm d c s hCell.effectiveCofibrations k j hj
    (rawStageEmbedding d hCell c s t hst j hj (rawSmallEquiv d hCell c s t hst k j hj x))

variable (j : O) (hj : ¬ IsMax j)
  (x : ((smallFront d hCell c s t hst k).attachCells j hj).ι)

abbrev smallLabel : ((smallFront d hCell c s t hst k).attachCells j hj).π x =
    (t.complex.attachCells j hj).π (rawSmallEquiv d hCell c s t hst k j hj x).1 :=
  RawCellularSubcomplexFrontStages.label d t.complex (T d hCell c s t hst)
    hCell.effectiveCofibrations k j hj x

abbrev largeLabel : ((largeFront d hCell c s k).attachCells j hj).π
    (stageIndex d hCell c s t hst k j hj x) =
    (c.attachCells j hj).π (t.cellIndex j hj (rawSmallEquiv d hCell c s t hst k j hj x).1) :=
  (RawCellularSubcomplexFrontStages.label d c s hCell.effectiveCofibrations k j hj
    (stageIndex d hCell c s t hst k j hj x)).trans
      (congrArg (c.attachCells j hj).π (stageIndex_raw d hCell c s t hst k j hj x))

/-- The cast uses the original raw labels of both occurrences. -/
theorem stageLabel : ((smallFront d hCell c s t hst k).attachCells j hj).π x =
    ((largeFront d hCell c s k).attachCells j hj).π (stageIndex d hCell c s t hst k j hj x) :=
  (smallLabel d hCell c s t hst k j hj x).trans
    ((t.label_eq j hj (rawSmallEquiv d hCell c s t hst k j hj x).1).trans
      (largeLabel d hCell c s t hst k j hj x).symm)

/-- The comparison carries the actual successor-stage cell, before taking either endpoint. -/
theorem stageCell :
    ((smallFront d hCell c s t hst k).attachCells j hj).cell x ≫
    (comparisonNat d hCell c s t hst k).app (Order.succ j) =
    eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (stageLabel d hCell c s t hst k j hj x)) ≫
      ((largeFront d hCell c s k).attachCells j hj).cell
        (stageIndex d hCell c s t hst k j hj x) := by
  let u := rawSmallEquiv d hCell c s t hst k j hj x
  let v := stageIndex d hCell c s t hst k j hj x
  let r := RawCellularSubcomplexFrontStages.rawEmbedding d c s hCell.effectiveCofibrations k j hj v
  let R := t.cellIndex j hj u.1
  let rightObj (p : d.I.toSet) := p.1.right
  let l := Order.succ j
  let g := (comparisonNat d hCell c s t hst k).app l
  let injS := pushout.inl ((T d hCell c s t hst).comparison.app l)
    ((completionCocone d c s k).ι.app l)
  let injL := pushout.inl (s.comparison.app l) ((completionCocone d c s k).ι.app l)
  let hS := smallLabel d hCell c s t hst k j hj x
  let hR := t.label_eq j hj u.1
  let hL := largeLabel d hCell c s t hst k j hj x
  have smallCell : ((smallFront d hCell c s t hst k).attachCells j hj).cell x =
      eqToHom (congrArg rightObj hS) ≫ ((t.complex.attachCells j hj).cell u.1 ≫ injS) :=
    RawCellularSubcomplexFrontStages.cell d t.complex (T d hCell c s t hst)
      hCell.effectiveCofibrations k j hj x
  have largeCell : ((largeFront d hCell c s k).attachCells j hj).cell v =
      eqToHom (congrArg rightObj hL) ≫ ((c.attachCells j hj).cell R ≫ injL) := by
    let e := stageIndex_raw d hCell c s t hst k j hj x
    have transport := ambientStageCell_transport d c j hj r R e
    have leg : ((largeFront d hCell c s k).attachCells j hj).cell v =
        eqToHom (congrArg rightObj
          (RawCellularSubcomplexFrontStages.label d c s hCell.effectiveCofibrations k j hj v)) ≫
            ((c.attachCells j hj).cell r ≫ injL) :=
      RawCellularSubcomplexFrontStages.cell d c s hCell.effectiveCofibrations k j hj v
    refine leg.trans ?_
    erw [← transport]
    simp only [← Category.assoc, eqToHom_trans]
    rfl
  have orig : (t.complex.attachCells j hj).cell u.1 ≫ t.comparison.app l =
      eqToHom (congrArg rightObj hR) ≫ (c.attachCells j hj).cell R := t.cell_eq j hj u.1
  change ((smallFront d hCell c s t hst k).attachCells j hj).cell x ≫ g =
    eqToHom (congrArg rightObj (stageLabel d hCell c s t hst k j hj x)) ≫
      ((largeFront d hCell c s k).attachCells j hj).cell v
  erw [smallCell, largeCell, Category.assoc, Category.assoc]
  have injCompare : injS ≫ g = t.comparison.app l ≫ injL :=
    comparisonNat_inl d hCell c s t hst k l
  erw [injCompare, ← Category.assoc ((t.complex.attachCells j hj).cell u.1), orig]
  have casts : eqToHom (congrArg rightObj hS) ≫ eqToHom (congrArg rightObj hR) =
      eqToHom (congrArg rightObj (stageLabel d hCell c s t hst k j hj x)) ≫
        eqToHom (congrArg rightObj hL) :=
    (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  have compare := congrArg (fun m => m ≫ ((c.attachCells j hj).cell R ≫ injL)) casts
  have reassociate := congrArg (fun m => eqToHom (congrArg rightObj hS) ≫ m)
    (Category.assoc (eqToHom (congrArg rightObj hR)) ((c.attachCells j hj).cell R) injL)
  exact reassociate.trans ((Category.assoc _ _ _).symm.trans
    (compare.trans (Category.assoc _ _ _)))

/-- The actual nested completed front as a subcomplex of the ambient completed front. -/
def selectedFront : CellularSubcomplex (largeFront d hCell c s k) where
  endpoint := smallPoint d hCell c s t hst k
  hom := pushout.inr (a d hCell c s t hst) k
  inclusion := CellularNestedRawFrontComparison.comparison d hCell c s t hst k
  complex := smallFront d hCell c s t hst k
  comparison := comparisonNat d hCell c s t hst k
  comparison_bot := comparisonNat_bot d hCell c s t hst k
  comparison_endpoint := comparisonNat_endpoint d hCell c s t hst k
  cellIndex := stageIndex d hCell c s t hst k
  label_eq := stageLabel d hCell c s t hst k
  cell_eq := stageCell d hCell c s t hst k

/-- The selected record gives the same whole occurrence map as the endpoint comparison. -/
theorem selectedFront_originalCell
    (z : (smallFront d hCell c s t hst k).Cells) :
    (selectedFront d hCell c s t hst k).originalCell z =
      CellularNestedRawFrontComparison.cellEmbedding d hCell c s t hst k z := by
  let E := RawCellularSubcomplexFrontComplex.rawEmbedding d c s hCell.effectiveCofibrations k
  apply E.injective
  rcases z with ⟨j, hj, x⟩
  let z : (smallFront d hCell c s t hst k).Cells := ⟨j, hj, x⟩
  let q := CellularNestedAbsoluteRawSupport.outsideEmbedding d hCell c s t hst
    (CellularNestedRawFrontComparison.frontToRaw d hCell t.complex (T d hCell c s t hst) k z)
  have h := congrArg (fun b : (c.attachCells j hj).ι => (⟨j, hj, b⟩ : c.Cells))
    (stageIndex_raw d hCell c s t hst k j hj x)
  exact h.trans ((RawCellularSubcomplexFrontComplex.rawToFront_image
    d c s hCell.effectiveCofibrations k q).symm)

/-- In the ambient complement of the seed, the record selects precisely the larger support. -/
theorem selectedFront_support (z : (largeFront d hCell c s k).Cells) :
    z ∈ (selectedFront d hCell c s t hst k).support ↔
      RawCellularSubcomplexFrontComplex.rawEmbedding d c s hCell.effectiveCofibrations k z ∈
        t.support := by
  refine Iff.trans ?_ (CellularNestedRawFrontComparison.cellEmbedding_range
    d hCell c s t hst k z)
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (selectedFront_originalCell d hCell c s t hst k x).symm.trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (selectedFront_originalCell d hCell c s t hst k x).trans hx⟩

end HomotopicalAlgebra.CellularNestedRawFrontSubcomplex
