/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexExtension
public import MathlibExt.AlgebraicTopology.RelativeCellComplex.MonoLift

/-!
# Original prefix complexes and exact subcomplex containment

The original closed prefix retains its given cells, labels, bottom isomorphism,
and cofans. Support inclusion gives a unique comparison at the endpoint and at
all original stages. Equal supports yield the corresponding isomorphisms of the
original presentations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite

section EffectiveCellularPrefixContainmentResearchPromotion

open CategoryTheory Limits MorphismProperty Opposite
open HomotopicalAlgebra.EffectiveCellularSubcomplexExtension

namespace HomotopicalAlgebra.EffectiveCellularSubcomplexExtension

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)

omit [OrderBot O] [SuccOrder O] [WellFoundedLT O] in
/-- A nonmaximal prefix stage is an actual nonmaximal original stage. -/
theorem prefixNotMax {j : O} (a : Set.Iic j) (ha : ¬ IsMax a) : ¬ IsMax a.1 := by
  rw [not_isMax_iff] at ha ⊢
  obtain ⟨b, hab⟩ := ha
  exact ⟨b.1, hab⟩

omit [OrderBot O] [SuccOrder O] [WellFoundedLT O] in
/-- A genuine prefix cell occurs strictly before its original endpoint stage. -/
theorem prefixStage_lt_endpoint {j : O} (a : Set.Iic j) (ha : ¬ IsMax a) : a.1 < j := by
  rw [not_isMax_iff] at ha
  obtain ⟨b, hab⟩ := ha
  exact lt_of_lt_of_le hab b.2

omit [OrderBot O] [WellFoundedLT O] in
/-- The exact original successor equality supplies the sole attachment target transport. -/
theorem prefixSuccessorEq {j : O} (a : Set.Iic j) (ha : ¬ IsMax a) :
    (Order.succ a).1 = Order.succ a.1 := Set.Iic.coe_succ_of_not_isMax ha

/-- The original closed-prefix composition retains its original root X and actual endpoint. -/
def prefixShape (j : O) :
    TransfiniteCompositionOfShape (Set.Iic j)
      (c.isoBot.inv ≫ c.F.map (homOfLE (bot_le : (⊥ : O) ≤ j))) where
  F := (Set.initialSegIic j).monotone.functor ⋙ c.F
  isoBot := c.isoBot
  isWellOrderContinuous := (c.toTransfiniteCompositionOfShape.iic j).isWellOrderContinuous
  incl := (c.toTransfiniteCompositionOfShape.iic j).incl
  isColimit := (c.toTransfiniteCompositionOfShape.iic j).isColimit
  fac := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Only the exact Iic successor target equality transports the actual original attaching arrow. -/
def prefixStepIso (j : O) (a : Set.Iic j) (ha : ¬ IsMax a) :
    Arrow.mk (c.F.map (homOfLE (Order.le_succ a.1))) ≅
      Arrow.mk ((prefixShape d c j).F.map (homOfLE (Order.le_succ a))) :=
  Arrow.isoMk (Iso.refl _)
    (c.F.mapIso (eqToIso (prefixSuccessorEq a ha).symm)) (by
      change 𝟙 _ ≫ c.F.map
        ((Set.initialSegIic j).monotone.functor.map (homOfLE (Order.le_succ a))) =
          c.F.map (homOfLE (Order.le_succ a.1)) ≫
            c.F.map (eqToHom (prefixSuccessorEq a ha).symm)
      rw [Category.id_comp, ← c.F.map_comp]
      congr 1)

/-- The actual original relative I complex restricts to its closed prefix with unchanged root. -/
def prefixComplex (j : O) :
    RelativeCellComplex.{w} (fun _ : Set.Iic j => d.I.homFamily)
      (c.isoBot.inv ≫ c.F.map (homOfLE (bot_le : (⊥ : O) ≤ j))) where
  __ := prefixShape d c j
  attachCells a ha := (c.attachCells a.1 (prefixNotMax a ha)).ofArrowIso (prefixStepIso d c j a ha)

/-- The prefix retains the exact original stage restriction. -/
theorem prefixComplex_functor (j : O) :
    (prefixComplex d c j).F = (Set.initialSegIic j).monotone.functor ⋙ c.F := rfl

/-- The original bottom isomorphism is retained literally. -/
theorem prefixComplex_isoBot (j : O) : (prefixComplex d c j).isoBot = c.isoBot := rfl

/-- Each actual prefix endpoint leg is the original original-stage map. -/
theorem prefixComplex_incl (j : O) (a : Set.Iic j) :
    (prefixComplex d c j).incl.app a = c.F.map (homOfLE a.2) := rfl

/-- Every original attaching source cofan is retained literally. -/
theorem prefixComplex_sourceCofan (j : O) (a : Set.Iic j) (ha : ¬ IsMax a) :
    ((prefixComplex d c j).attachCells a ha).cofan₁ =
      (c.attachCells a.1 (prefixNotMax a ha)).cofan₁ := rfl

/-- Every original attaching target cofan is retained literally. -/
theorem prefixComplex_targetCofan (j : O) (a : Set.Iic j) (ha : ¬ IsMax a) :
    ((prefixComplex d c j).attachCells a ha).cofan₂ =
      (c.attachCells a.1 (prefixNotMax a ha)).cofan₂ := rfl

/-- Each original generator label is retained literally at its same original stage. -/
theorem prefixComplex_label (j : O) (a : Set.Iic j) (ha : ¬ IsMax a)
    (k : (c.attachCells a.1 (prefixNotMax a ha)).ι) :
    ((prefixComplex d c j).attachCells a ha).π k =
      (c.attachCells a.1 (prefixNotMax a ha)).π k := rfl

/-- The original coproduct of generating arrows is retained literally. -/
theorem prefixComplex_attachingMap (j : O) (a : Set.Iic j) (ha : ¬ IsMax a) :
    ((prefixComplex d c j).attachCells a ha).m = (c.attachCells a.1 (prefixNotMax a ha)).m := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every original attaching-domain map is retained at its exact original prefix stage. -/
theorem prefixComplex_boundary (j : O) (a : Set.Iic j) (ha : ¬ IsMax a)
    (k : (c.attachCells a.1 (prefixNotMax a ha)).ι) :
    boundary d (prefixComplex d c j) a ha k = boundary d c a.1 (prefixNotMax a ha) k := by
  change (c.attachCells a.1 (prefixNotMax a ha)).cofan₁.inj k ≫
    ((c.attachCells a.1 (prefixNotMax a ha)).g₁ ≫ 𝟙 _) =
      (c.attachCells a.1 (prefixNotMax a ha)).cofan₁.inj k ≫
        (c.attachCells a.1 (prefixNotMax a ha)).g₁
  rw [Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Each actual prefix cell keeps the original cell map and exact successor target transport. -/
theorem prefixComplex_cell (j : O) (a : Set.Iic j) (ha : ¬ IsMax a)
    (k : (c.attachCells a.1 (prefixNotMax a ha)).ι) :
    ((prefixComplex d c j).attachCells a ha).cell k =
      (c.attachCells a.1 (prefixNotMax a ha)).cell k ≫
        c.F.map (eqToHom (prefixSuccessorEq a ha).symm) := by
  change (c.attachCells a.1 (prefixNotMax a ha)).cofan₂.inj k ≫
    ((c.attachCells a.1 (prefixNotMax a ha)).g₂ ≫
      c.F.map (eqToHom (prefixSuccessorEq a ha).symm)) = _
  exact (Category.assoc _ _ _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A prefix occurrence includes by the exact original cell map to the actual original stage j. -/
theorem prefixComplex_cell_inclusion (j : O) (a : Set.Iic j) (ha : ¬ IsMax a)
    (k : (c.attachCells a.1 (prefixNotMax a ha)).ι) :
    (({ j := a, hj := ha, k := k } : (prefixComplex d c j).Cells)).ι =
      (c.attachCells a.1 (prefixNotMax a ha)).cell k ≫
        c.F.map (homOfLE (Order.succ_le_of_lt (prefixStage_lt_endpoint a ha))) := by
  dsimp only [RelativeCellComplex.Cells.ι]
  rw [prefixComplex_cell, prefixComplex_incl, Category.assoc, ← c.F.map_comp]
  congr 1

variable (t : CellularSubcomplex c)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The original subcomplex restricts to a genuine subcomplex of the same original closed prefix. -/
def prefixSubcomplex (j : O) : CellularSubcomplex (prefixComplex d c j) where
  endpoint := t.complex.F.obj j
  hom := t.complex.isoBot.inv ≫ t.complex.F.map (homOfLE (bot_le : (⊥ : O) ≤ j))
  inclusion := t.comparison.app j
  complex := prefixComplex d t.complex j
  comparison := Functor.whiskerLeft (Set.initialSegIic j).monotone.functor t.comparison
  comparison_bot := t.comparison_bot
  comparison_endpoint a := t.comparison.naturality (homOfLE a.2)
  cellIndex a ha := t.cellIndex a.1 (prefixNotMax a ha)
  label_eq a ha k := t.label_eq a.1 (prefixNotMax a ha) k
  cell_eq a ha k := by
    rw [prefixComplex_cell, prefixComplex_cell]
    change ((t.complex.attachCells a.1 (prefixNotMax a ha)).cell k ≫
        t.complex.F.map (eqToHom (prefixSuccessorEq a ha).symm)) ≫
          t.comparison.app (Order.succ a).1 =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.label_eq a.1 (prefixNotMax a ha) k)) ≫
        ((c.attachCells a.1 (prefixNotMax a ha)).cell (t.cellIndex a.1 (prefixNotMax a ha) k) ≫
          c.F.map (eqToHom (prefixSuccessorEq a ha).symm))
    rw [Category.assoc, t.comparison.naturality,
      ← Category.assoc, t.cell_eq, Category.assoc]

/-- The prefix subcomplex endpoint is exactly its original stage endpoint. -/
theorem prefixSubcomplex_endpoint (j : O) :
    (prefixSubcomplex d c t j).endpoint = t.complex.F.obj j := rfl

/-- The prefix inclusion is exactly the original natural comparison at that stage. -/
theorem prefixSubcomplex_inclusion (j : O) :
    (prefixSubcomplex d c t j).inclusion = t.comparison.app j := rfl

/-- The original occurrence embedding is retained literally in every prefix attachment. -/
theorem prefixSubcomplex_cellIndex (j : O) (a : Set.Iic j) (ha : ¬ IsMax a) :
    (prefixSubcomplex d c t j).cellIndex a ha = t.cellIndex a.1 (prefixNotMax a ha) := rfl

end HomotopicalAlgebra.EffectiveCellularSubcomplexExtension

namespace HomotopicalAlgebra.EffectiveCellularSubcomplexContainment

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (t u : CellularSubcomplex c)

/-- Containment is inclusion of the actual selected original occurrence supports. -/
def SupportLE : Prop := Set.range t.originalCell ⊆ Set.range u.originalCell

/-- Every original subcomplex contains its own exact original occurrences. -/
theorem supportRefl : SupportLE d c t t := Set.Subset.refl _

/-- Actual original occurrence support inclusion composes. -/
theorem supportTrans (v : CellularSubcomplex c) (H : SupportLE d c t u) (K : SupportLE d c u v) :
    SupportLE d c t v := fun _ ha => K (H ha)

/-- Original occurrence selection is injective, as retained by the original cell embeddings. -/
theorem originalCell_injective : Function.Injective t.originalCell := t.cellEmbedding.injective

/-- An actual support inclusion selects a cell occurrence from the original larger subcomplex. -/
def supportCell (H : SupportLE d c t u) (a : t.complex.Cells) : u.complex.Cells :=
  (H ⟨a, rfl⟩).choose

/-- Selection retains the exact original ambient occurrence. -/
theorem supportCell_original (H : SupportLE d c t u) (a : t.complex.Cells) :
    u.originalCell (supportCell d c t u H a) = t.originalCell a := (H ⟨a, rfl⟩).choose_spec

/-- Selection retains the actual original ordinal of the cell occurrence. -/
theorem supportCell_stage (H : SupportLE d c t u) (a : t.complex.Cells) :
    (supportCell d c t u H a).j = a.j :=
  congrArg (fun b : c.Cells => b.j) (supportCell_original d c t u H a)

/-- The support containment gives an actual injection of original selected occurrences. -/
def supportCellEmbedding (H : SupportLE d c t u) : t.complex.Cells ↪ u.complex.Cells where
  toFun := supportCell d c t u H
  inj' := by
    intro a b hab
    apply originalCell_injective d c t
    exact (supportCell_original d c t u H a).symm.trans
      ((congrArg u.originalCell hab).trans (supportCell_original d c t u H b))

/-- Matching original occurrences retain their original generating label. -/
theorem cellLabelEq (a : t.complex.Cells) (b : u.complex.Cells)
    (hab : u.originalCell b = t.originalCell a) : a.i = b.i :=
  (t.originalCell_label a).trans
    ((congrArg (fun z : c.Cells => z.i) hab).symm.trans (u.originalCell_label b).symm)

/-- Exact equality of original occurrences transports their actual ambient cell map. -/
theorem ambientCell_transport (a b : c.Cells) (e : a = b) :
    eqToHom (congrArg (fun z : c.Cells => z.i.1.right) e) ≫ b.ι = a.ι := by
  cases e
  simp

/-- The original matching cell map has its actual target in the larger original subcomplex. -/
def cellMapInto (a : t.complex.Cells) (b : u.complex.Cells)
    (hab : u.originalCell b = t.originalCell a) : a.i.1.right ⟶ u.endpoint :=
  eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (cellLabelEq d c t u a b hab)) ≫ b.ι

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The original cell target map recovers the exact original ambient inclusion. -/
theorem cellMapInto_ambient (a : t.complex.Cells) (b : u.complex.Cells)
    (hab : u.originalCell b = t.originalCell a) :
    cellMapInto d c t u a b hab ≫ u.inclusion = a.ι ≫ t.inclusion := by
  dsimp only [cellMapInto]
  calc
    _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (cellLabelEq d c t u a b hab)) ≫
        (b.ι ≫ u.inclusion) := Category.assoc _ _ _
    _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (cellLabelEq d c t u a b hab)) ≫
        (eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (u.originalCell_label b)) ≫
          (u.originalCell b).ι) :=
            congrArg (fun z => eqToHom
              (congrArg (fun p : d.I.toSet => p.1.right) (cellLabelEq d c t u a b hab)) ≫ z)
                (u.originalCell_inclusion b)
    _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.originalCell_label a)) ≫
        (eqToHom (congrArg (fun z : c.Cells => z.i.1.right) hab.symm) ≫
          (u.originalCell b).ι) := by simp only [← Category.assoc, eqToHom_trans]
    _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.originalCell_label a)) ≫
        (t.originalCell a).ι := congrArg
          (fun z =>
            eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.originalCell_label a)) ≫ z)
            (ambientCell_transport d c (t.originalCell a) (u.originalCell b) hab.symm)
    _ = a.ι ≫ t.inclusion := (t.originalCell_inclusion a).symm

/-- Original attaching occurrences inject into the actual original full cell family. -/
def occurrenceEmbedding (j : O) (hj : ¬ IsMax j) : (c.attachCells j hj).ι ↪ c.Cells where
  toFun k := { j := j, hj := hj, k := k }
  inj' := by
    intro a b hab
    cases hab
    rfl

/-- Support containment supplies an original occurrence at the same original stage. -/
theorem existsStageCell (H : SupportLE d c t u) (j : O) (hj : ¬ IsMax j)
    (k : (t.complex.attachCells j hj).ι) :
    ∃ a : (u.complex.attachCells j hj).ι, u.cellIndex j hj a = t.cellIndex j hj k := by
  let a : t.complex.Cells := { j := j, hj := hj, k := k }
  obtain ⟨b, hb⟩ := H ⟨a, rfl⟩
  rcases b with ⟨j', hj', k'⟩
  have hj'j : j' = j := congrArg (fun z : c.Cells => z.j) hb
  subst j'
  refine ⟨k', ?_⟩
  apply (occurrenceEmbedding d c j hj).injective
  exact hb

/-- The selected larger occurrence remains in its actual original attaching family. -/
def stageCell (H : SupportLE d c t u) (j : O) (hj : ¬ IsMax j)
    (k : (t.complex.attachCells j hj).ι) : (u.complex.attachCells j hj).ι :=
  (existsStageCell d c t u H j hj k).choose

/-- The two original stage occurrences select precisely the same ambient cell. -/
theorem stageCell_original (H : SupportLE d c t u) (j : O) (hj : ¬ IsMax j)
    (k : (t.complex.attachCells j hj).ι) :
    u.cellIndex j hj (stageCell d c t u H j hj k) = t.cellIndex j hj k :=
  (existsStageCell d c t u H j hj k).choose_spec

/-- Each original attaching-family map is an actual occurrence embedding. -/
def stageCellEmbedding (H : SupportLE d c t u) (j : O) (hj : ¬ IsMax j) :
    (t.complex.attachCells j hj).ι ↪ (u.complex.attachCells j hj).ι where
  toFun := stageCell d c t u H j hj
  inj' := by
    intro a b hab
    apply (t.cellIndex j hj).injective
    exact (stageCell_original d c t u H j hj a).symm.trans
      ((congrArg (u.cellIndex j hj) hab).trans (stageCell_original d c t u H j hj b))

/-- The stage occurrence embedding retains the actual original generator label. -/
theorem stageCell_label (H : SupportLE d c t u) (j : O) (hj : ¬ IsMax j)
    (k : (t.complex.attachCells j hj).ι) :
    (t.complex.attachCells j hj).π k =
      (u.complex.attachCells j hj).π (stageCell d c t u H j hj k) :=
  (t.label_eq j hj k).trans
    ((congrArg (c.attachCells j hj).π (stageCell_original d c t u H j hj k)).symm.trans
      (u.label_eq j hj (stageCell d c t u H j hj k)).symm)

/-- Support containment restricts to the genuine original closed-prefix subcomplexes. -/
theorem prefixSupportLE (H : SupportLE d c t u) (j : O) :
    SupportLE d (prefixComplex d c j) (prefixSubcomplex d c t j) (prefixSubcomplex d c u j) := by
  intro z hz
  obtain ⟨a, rfl⟩ := hz
  let k := stageCell d c t u H a.j.1 (prefixNotMax a.j a.hj) a.k
  let b : (prefixSubcomplex d c u j).complex.Cells := { j := a.j, hj := a.hj, k := k }
  refine ⟨b, ?_⟩
  exact congrArg
    (fun k : (c.attachCells a.j.1 (prefixNotMax a.j a.hj)).ι =>
      ({ j := a.j, hj := a.hj, k := k } : (prefixComplex d c j).Cells))
        (stageCell_original d c t u H a.j.1 (prefixNotMax a.j a.hj) a.k)

/-- Exact equality of stage occurrences transports their actual original target-stage map. -/
theorem ambientStageCell_transport (j : O) (hj : ¬ IsMax j)
    (a b : (c.attachCells j hj).ι) (e : a = b) :
    eqToHom (congrArg (fun k => ((c.attachCells j hj).π k).1.right) e) ≫
      (c.attachCells j hj).cell b = (c.attachCells j hj).cell a := by
  cases e
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two matched original cell maps have precisely the same original target-stage comparison. -/
theorem stageCellMap_ambient (H : SupportLE d c t u) (j : O) (hj : ¬ IsMax j)
    (k : (t.complex.attachCells j hj).ι) :
    (t.complex.attachCells j hj).cell k ≫ t.comparison.app (Order.succ j) =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (stageCell_label d c t u H j hj k)) ≫
        ((u.complex.attachCells j hj).cell (stageCell d c t u H j hj k) ≫
          u.comparison.app (Order.succ j)) := by
  calc
    _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.label_eq j hj k)) ≫
        (c.attachCells j hj).cell (t.cellIndex j hj k) := t.cell_eq j hj k
    _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.label_eq j hj k)) ≫
        (eqToHom (congrArg (fun a => ((c.attachCells j hj).π a).1.right)
          (stageCell_original d c t u H j hj k).symm) ≫
            (c.attachCells j hj).cell (u.cellIndex j hj (stageCell d c t u H j hj k))) :=
              congrArg (fun z =>
                eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (t.label_eq j hj k)) ≫ z)
                (ambientStageCell_transport d c j hj _ _
                  (stageCell_original d c t u H j hj k).symm).symm
    _ = eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (stageCell_label d c t u H j hj k)) ≫
        (eqToHom (congrArg (fun p : d.I.toSet => p.1.right)
          (u.label_eq j hj (stageCell d c t u H j hj k))) ≫
            (c.attachCells j hj).cell (u.cellIndex j hj (stageCell d c t u H j hj k))) := by
              simp only [← Category.assoc, eqToHom_trans]
    _ = _ := congrArg
      (fun z =>
        eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (stageCell_label d c t u H j hj k)) ≫ z)
        (u.cell_eq j hj (stageCell d c t u H j hj k)).symm

variable (h : EffectiveCofibrations C)

include h in
/-- Actual support containment constructs an endpoint map from the original root and cells. -/
theorem existsContainmentMap (H : SupportLE d c t u) :
    ∃ m : t.endpoint ⟶ u.endpoint, m ≫ u.inclusion = t.inclusion := by
  let _ : Mono u.inclusion := inclusionMono d c h u
  exact t.complex.exists_lift_through_mono t.inclusion u.inclusion u.hom
    (u.fac.trans t.fac.symm)
    (fun a => cellMapInto d c t u a (supportCell d c t u H a) (supportCell_original d c t u H a))
    (fun a => cellMapInto_ambient d c t u a (supportCell d c t u H a)
      (supportCell_original d c t u H a))

/-- The actual map into the larger original subcomplex is chosen from the proved construction. -/
def containmentMap (H : SupportLE d c t u) : t.endpoint ⟶ u.endpoint :=
  (existsContainmentMap d c t u h H).choose

/-- The actual endpoint map retains its original ambient endpoint comparison. -/
theorem containmentMap_ambient (H : SupportLE d c t u) :
    containmentMap d c t u h H ≫ u.inclusion = t.inclusion :=
  (existsContainmentMap d c t u h H).choose_spec

/-- The map preserves the exact original root X. -/
theorem containmentMap_root (H : SupportLE d c t u) :
    t.hom ≫ containmentMap d c t u h H = u.hom := by
  let _ : Mono u.inclusion := inclusionMono d c h u
  apply (cancel_mono u.inclusion).1
  rw [Category.assoc, containmentMap_ambient, t.fac, u.fac]

/-- Monicity determines every original endpoint comparison uniquely. -/
theorem containmentMap_unique (H : SupportLE d c t u) (m : t.endpoint ⟶ u.endpoint)
    (hm : m ≫ u.inclusion = t.inclusion) : m = containmentMap d c t u h H := by
  let _ : Mono u.inclusion := inclusionMono d c h u
  exact (cancel_mono u.inclusion).1 (hm.trans (containmentMap_ambient d c t u h H).symm)

/-- Every matching original cell map is preserved by the actual endpoint comparison. -/
theorem containmentMap_cell (H : SupportLE d c t u) (a : t.complex.Cells) (b : u.complex.Cells)
    (hab : u.originalCell b = t.originalCell a) :
    a.ι ≫ containmentMap d c t u h H = cellMapInto d c t u a b hab := by
  let _ : Mono u.inclusion := inclusionMono d c h u
  apply (cancel_mono u.inclusion).1
  rw [Category.assoc, containmentMap_ambient]
  exact (cellMapInto_ambient d c t u a b hab).symm

include h in
/-- The proved prefix inclusion gives monicity of every original stage comparison. -/
theorem stageComparisonMono (v : CellularSubcomplex c) (j : O) : Mono (v.comparison.app j) := by
  simpa only [prefixSubcomplex_endpoint, prefixSubcomplex_inclusion] using
    inclusionMono d (prefixComplex d c j) h (prefixSubcomplex d c v j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual endpoint containment of exact prefixes supplies every original stage map. -/
def stageMap (H : SupportLE d c t u) (j : O) : t.complex.F.obj j ⟶ u.complex.F.obj j :=
  containmentMap d (prefixComplex d c j) (prefixSubcomplex d c t j) (prefixSubcomplex d c u j) h
    (prefixSupportLE d c t u H j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every original stage map retains its original ambient natural comparison. -/
theorem stageMap_ambient (H : SupportLE d c t u) (j : O) :
    stageMap d c t u h H j ≫ u.comparison.app j = t.comparison.app j :=
  containmentMap_ambient d (prefixComplex d c j)
    (prefixSubcomplex d c t j) (prefixSubcomplex d c u j) h (prefixSupportLE d c t u H j)

/-- Every original stage comparison is determined uniquely by its ambient comparison. -/
theorem stageMap_unique (H : SupportLE d c t u) (j : O) (m : t.complex.F.obj j ⟶ u.complex.F.obj j)
    (hm : m ≫ u.comparison.app j = t.comparison.app j) : m = stageMap d c t u h H j := by
  let _ : Mono (u.comparison.app j) := stageComparisonMono d c h u j
  exact (cancel_mono (u.comparison.app j)).1 (hm.trans (stageMap_ambient d c t u h H j).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every original selected cell keeps its exact original same-stage label and target map. -/
theorem stageMap_cell (H : SupportLE d c t u) (j : O) (hj : ¬ IsMax j)
    (k : (t.complex.attachCells j hj).ι) :
    (t.complex.attachCells j hj).cell k ≫ stageMap d c t u h H (Order.succ j) =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (stageCell_label d c t u H j hj k)) ≫
        (u.complex.attachCells j hj).cell (stageCell d c t u H j hj k) := by
  let _ : Mono (u.comparison.app (Order.succ j)) := stageComparisonMono d c h u (Order.succ j)
  apply (cancel_mono (u.comparison.app (Order.succ j))).1
  rw [Category.assoc, stageMap_ambient]
  simpa only [Category.assoc] using stageCellMap_ambient d c t u H j hj k

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The original stage maps commute with every original order morphism. -/
theorem stageMap_naturality (H : SupportLE d c t u) {j k : O} (a : j ⟶ k) :
    t.complex.F.map a ≫ stageMap d c t u h H k =
      stageMap d c t u h H j ≫ u.complex.F.map a := by
  let _ : Mono (u.comparison.app k) := stageComparisonMono d c h u k
  apply (cancel_mono (u.comparison.app k)).1
  rw [Category.assoc, stageMap_ambient, Category.assoc, u.comparison.naturality,
    ← Category.assoc, stageMap_ambient]
  exact t.comparison.naturality a

/-- The actual whole natural transformation is assembled on the unchanged original ordinal. -/
def comparison (H : SupportLE d c t u) : t.complex.F ⟶ u.complex.F where
  app j := stageMap d c t u h H j
  naturality _ _ a := stageMap_naturality d c t u h H a

/-- The whole comparison recovers the original ambient natural transformation. -/
theorem comparison_ambient (H : SupportLE d c t u) :
    comparison d c t u h H ≫ u.comparison = t.comparison := by
  ext j
  exact stageMap_ambient d c t u h H j

/-- All actual original source stages retain the original endpoint cocone maps. -/
theorem comparison_endpoint (H : SupportLE d c t u) (j : O) :
    t.complex.incl.app j ≫ containmentMap d c t u h H =
      (comparison d c t u h H).app j ≫ u.complex.incl.app j := by
  change t.complex.incl.app j ≫ containmentMap d c t u h H =
    stageMap d c t u h H j ≫ u.complex.incl.app j
  let _ : Mono u.inclusion := inclusionMono d c h u
  apply (cancel_mono u.inclusion).1
  rw [Category.assoc, containmentMap_ambient, t.comparison_endpoint,
    Category.assoc, u.comparison_endpoint, ← Category.assoc, stageMap_ambient]

/-- The actual bottom comparison preserves the original root isomorphisms. -/
theorem comparison_bot (H : SupportLE d c t u) :
    t.complex.isoBot.inv ≫ (comparison d c t u h H).app ⊥ = u.complex.isoBot.inv := by
  change t.complex.isoBot.inv ≫ stageMap d c t u h H ⊥ = u.complex.isoBot.inv
  let _ : Mono (u.comparison.app ⊥) := stageComparisonMono d c h u ⊥
  apply (cancel_mono (u.comparison.app ⊥)).1
  rw [Category.assoc, stageMap_ambient, t.comparison_bot, u.comparison_bot]

/-- Every actual full stage comparison is determined uniquely by its original ambient map. -/
theorem comparison_unique (H : SupportLE d c t u) (a : t.complex.F ⟶ u.complex.F)
    (ha : a ≫ u.comparison = t.comparison) : a = comparison d c t u h H := by
  ext j
  exact stageMap_unique d c t u h H j (a.app j) (NatTrans.congr_app ha j)

/-- Containment presents the original t as a genuine original subcomplex of the original u. -/
def asSubcomplex (H : SupportLE d c t u) : CellularSubcomplex u.complex where
  endpoint := t.endpoint
  hom := t.hom
  inclusion := containmentMap d c t u h H
  complex := t.complex
  comparison := comparison d c t u h H
  comparison_bot := comparison_bot d c t u h H
  comparison_endpoint j := comparison_endpoint d c t u h H j
  cellIndex j hj := stageCellEmbedding d c t u H j hj
  label_eq j hj k := stageCell_label d c t u H j hj k
  cell_eq j hj k := stageMap_cell d c t u h H j hj k

/-- The containment presentation retains the exact original smaller complex. -/
theorem asSubcomplex_complex (H : SupportLE d c t u) :
    (asSubcomplex d c t u h H).complex = t.complex := rfl

/-- Its original inclusion is exactly the actual constructed containment map. -/
theorem asSubcomplex_inclusion (H : SupportLE d c t u) :
    (asSubcomplex d c t u h H).inclusion = containmentMap d c t u h H := rfl

/-- Its original stage comparison is exactly the constructed whole natural transformation. -/
theorem asSubcomplex_comparison (H : SupportLE d c t u) :
    (asSubcomplex d c t u h H).comparison = comparison d c t u h H := rfl

/-- The actual relative inclusion is a cofibration because this is a genuine original subcomplex. -/
theorem containmentMap_cofibration (H : SupportLE d c t u) :
    cofibrations C (containmentMap d c t u h H) :=
  inclusionCofibration d u.complex h (asSubcomplex d c t u h H)

/-- The proved original containment cofibration is an actual monomorphism. -/
theorem containmentMap_mono (H : SupportLE d c t u) : Mono (containmentMap d c t u h H) :=
  h.mono_of_cofibration _ (containmentMap_cofibration d c t u h H)

/-- The proved original containment cofibration retains its regular-mono presentation. -/
def containmentMapRegularMono (H : SupportLE d c t u) : RegularMono (containmentMap d c t u h H) :=
  h.effectivePresentation _ (containmentMap_cofibration d c t u h H)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every original stage containment is a cofibration of genuine original prefix subcomplexes. -/
theorem stageMap_cofibration (H : SupportLE d c t u) (j : O) :
    cofibrations C (stageMap d c t u h H j) :=
  containmentMap_cofibration d (prefixComplex d c j)
    (prefixSubcomplex d c t j) (prefixSubcomplex d c u j) h (prefixSupportLE d c t u H j)

/-- The original stage containment is an actual monomorphism. -/
theorem stageMap_mono (H : SupportLE d c t u) (j : O) : Mono (stageMap d c t u h H j) :=
  h.mono_of_cofibration _ (stageMap_cofibration d c t u h H j)

/-- The original stage containment retains its actual regular-mono presentation. -/
def stageMapRegularMono (H : SupportLE d c t u) (j : O) : RegularMono (stageMap d c t u h H j) :=
  h.effectivePresentation _ (stageMap_cofibration d c t u h H j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every exact prefix containment retains the original root map to that original stage. -/
theorem stageMap_root (H : SupportLE d c t u) (j : O) :
    (t.complex.isoBot.inv ≫ t.complex.F.map (homOfLE (bot_le : (⊥ : O) ≤ j))) ≫
      stageMap d c t u h H j =
        u.complex.isoBot.inv ≫ u.complex.F.map (homOfLE (bot_le : (⊥ : O) ≤ j)) :=
  containmentMap_root d (prefixComplex d c j)
    (prefixSubcomplex d c t j) (prefixSubcomplex d c u j) h (prefixSupportLE d c t u H j)

/-- An original support self-inclusion gives precisely the original identity map. -/
theorem containmentMap_refl (H : SupportLE d c t t) : containmentMap d c t t h H = 𝟙 t.endpoint :=
  (containmentMap_unique d c t t h H (𝟙 t.endpoint) (Category.id_comp _)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Original endpoint containment comparisons compose along original support inclusion. -/
theorem containmentMap_comp (v : CellularSubcomplex c) (H : SupportLE d c t u)
    (K : SupportLE d c u v) :
    containmentMap d c t u h H ≫ containmentMap d c u v h K =
      containmentMap d c t v h (supportTrans d c t u v H K) := by
  apply containmentMap_unique d c t v h (supportTrans d c t u v H K)
  rw [Category.assoc, containmentMap_ambient, containmentMap_ambient]

/-- Original stage self-containment is precisely the original stage identity. -/
theorem stageMap_refl (H : SupportLE d c t t) (j : O) :
    stageMap d c t t h H j = 𝟙 (t.complex.F.obj j) :=
  (stageMap_unique d c t t h H j (𝟙 _) (Category.id_comp _)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Containment comparisons compose at every original stage. -/
theorem stageMap_comp (v : CellularSubcomplex c) (H : SupportLE d c t u)
    (K : SupportLE d c u v) (j : O) :
    stageMap d c t u h H j ≫ stageMap d c u v h K j =
      stageMap d c t v h (supportTrans d c t u v H K) j := by
  apply stageMap_unique d c t v h (supportTrans d c t u v H K) j
  rw [Category.assoc, stageMap_ambient, stageMap_ambient]

/-- The whole comparison of an original support with itself is its exact natural identity. -/
theorem comparison_refl (H : SupportLE d c t t) : comparison d c t t h H = 𝟙 t.complex.F := by
  ext j
  exact stageMap_refl d c t h H j

/-- The whole original natural comparisons compose on the unchanged original ordinal. -/
theorem comparison_comp (v : CellularSubcomplex c) (H : SupportLE d c t u) (K : SupportLE d c u v) :
    comparison d c t u h H ≫ comparison d c u v h K =
      comparison d c t v h (supportTrans d c t u v H K) := by
  ext j
  exact stageMap_comp d c t u h v H K j

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equal original supports give inverse actual endpoint comparisons. -/
def endpointIso (e : Set.range t.originalCell = Set.range u.originalCell) :
    t.endpoint ≅ u.endpoint where
  hom := containmentMap d c t u h e.le
  inv := containmentMap d c u t h e.ge
  hom_inv_id := by
    let _ : Mono t.inclusion := inclusionMono d c h t
    apply (cancel_mono t.inclusion).1
    rw [Category.assoc, containmentMap_ambient, containmentMap_ambient, Category.id_comp]
  inv_hom_id := by
    let _ : Mono u.inclusion := inclusionMono d c h u
    apply (cancel_mono u.inclusion).1
    rw [Category.assoc, containmentMap_ambient, containmentMap_ambient, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equal original supports give inverse actual comparisons at every original stage. -/
def stageIso (e : Set.range t.originalCell = Set.range u.originalCell) (j : O) :
    t.complex.F.obj j ≅ u.complex.F.obj j where
  hom := stageMap d c t u h e.le j
  inv := stageMap d c u t h e.ge j
  hom_inv_id := by
    let _ : Mono (t.comparison.app j) := stageComparisonMono d c h t j
    apply (cancel_mono (t.comparison.app j)).1
    rw [Category.assoc, stageMap_ambient, stageMap_ambient, Category.id_comp]
  inv_hom_id := by
    let _ : Mono (u.comparison.app j) := stageComparisonMono d c h u j
    apply (cancel_mono (u.comparison.app j)).1
    rw [Category.assoc, stageMap_ambient, stageMap_ambient, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equal original supports retain the actual whole original stage comparison isomorphism. -/
def comparisonIso (e : Set.range t.originalCell = Set.range u.originalCell) :
    t.complex.F ≅ u.complex.F :=
  NatIso.ofComponents (fun j => stageIso d c t u h e j)
    (fun a => stageMap_naturality d c t u h e.le a)

/-- The endpoint isomorphism preserves the exact original root. -/
theorem endpointIso_root (e : Set.range t.originalCell = Set.range u.originalCell) :
    t.hom ≫ (endpointIso d c t u h e).hom = u.hom :=
  containmentMap_root d c t u h e.le

/-- The endpoint isomorphism preserves the exact original ambient endpoint inclusion. -/
theorem endpointIso_ambient (e : Set.range t.originalCell = Set.range u.originalCell) :
    (endpointIso d c t u h e).hom ≫ u.inclusion = t.inclusion :=
  containmentMap_ambient d c t u h e.le

/-- The stage isomorphisms preserve every original ambient stage comparison. -/
theorem stageIso_ambient (e : Set.range t.originalCell = Set.range u.originalCell) (j : O) :
    (stageIso d c t u h e j).hom ≫ u.comparison.app j = t.comparison.app j :=
  stageMap_ambient d c t u h e.le j

/-- The whole original comparison isomorphism preserves the actual ambient natural map. -/
theorem comparisonIso_ambient (e : Set.range t.originalCell = Set.range u.originalCell) :
    (comparisonIso d c t u h e).hom ≫ u.comparison = t.comparison :=
  comparison_ambient d c t u h e.le

/-- The actual endpoint and stage isomorphisms commute with every original endpoint cocone leg. -/
theorem isomorphism_endpoint (e : Set.range t.originalCell = Set.range u.originalCell) (j : O) :
    t.complex.incl.app j ≫ (endpointIso d c t u h e).hom =
      (stageIso d c t u h e j).hom ≫ u.complex.incl.app j :=
  comparison_endpoint d c t u h e.le j

/-- The endpoint isomorphism retains each actual matched original generator codomain map. -/
theorem endpointIso_cell (e : Set.range t.originalCell = Set.range u.originalCell)
    (a : t.complex.Cells) (b : u.complex.Cells) (hab : u.originalCell b = t.originalCell a) :
    a.ι ≫ (endpointIso d c t u h e).hom = cellMapInto d c t u a b hab :=
  containmentMap_cell d c t u h e.le a b hab

/-- The stage isomorphism retains the exact original stage root. -/
theorem stageIso_root (e : Set.range t.originalCell = Set.range u.originalCell) (j : O) :
    (t.complex.isoBot.inv ≫ t.complex.F.map (homOfLE (bot_le : (⊥ : O) ≤ j))) ≫
      (stageIso d c t u h e j).hom =
        u.complex.isoBot.inv ≫ u.complex.F.map (homOfLE (bot_le : (⊥ : O) ≤ j)) :=
  stageMap_root d c t u h e.le j

/-- The stage isomorphism retains the actual original selected cell and its original generator. -/
theorem stageIso_cell (e : Set.range t.originalCell = Set.range u.originalCell)
    (j : O) (hj : ¬ IsMax j) (k : (t.complex.attachCells j hj).ι) :
    (t.complex.attachCells j hj).cell k ≫ (stageIso d c t u h e (Order.succ j)).hom =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right) (stageCell_label d c t u e.le j hj k)) ≫
        (u.complex.attachCells j hj).cell (stageCell d c t u e.le j hj k) :=
  stageMap_cell d c t u h e.le j hj k

end HomotopicalAlgebra.EffectiveCellularSubcomplexContainment

end EffectiveCellularPrefixContainmentResearchPromotion
