/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.CategoryTheory.SmallObject.OriginalCellularCompactness

/-!
# Original occurrences and stage maps of a cellular subcomplex

The support is the range of the original cell embedding. The root and each
selected generator have their literal maps at all original stages and at the
endpoint, compatible with the supplied comparison of presentations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w w' t u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.CellularSubcomplex

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f}
  (t : CellularSubcomplex c)

/-- The literal original occurrences selected by the supplied subcomplex. -/
def support : Set c.Cells := Set.range t.originalCell

/-- No two selected cells become the same original occurrence. -/
theorem originalCell_injective : Function.Injective t.originalCell := by
  intro a b hab
  apply t.cellEmbedding.injective
  exact hab

/-- Membership retains the actual selected occurrence and its original label. -/
theorem mem_support (a : c.Cells) :
    a ∈ t.support ↔ ∃ b : t.complex.Cells, t.originalCell b = a := Iff.rfl

/-- The support cardinal is exactly the cardinal of the genuine selected cells. -/
theorem support_cardinal : Cardinal.mk t.support = Cardinal.mk t.complex.Cells :=
  Cardinal.mk_range_eq t.originalCell t.originalCell_injective

/-- Every actual occurrence belongs to the full original complex. -/
theorem full_support : (full c).support = Set.univ := by
  ext a
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨a, rfl⟩

end HomotopicalAlgebra.CellularSubcomplex

namespace HomotopicalAlgebra.RelativeCellComplex

variable {C : Type u} [Category.{v} C]
  {O : Type w'} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {α : O → Type t} {A B : (j : O) → α j → C}
  {basicCell : (j : O) → (k : α j) → A j k ⟶ B j k}
  {X Y : C} {f : X ⟶ Y} (c : RelativeCellComplex.{w} basicCell f)

/-- The original root map into an unchanged original stage. -/
def rootAtStage (j : O) : X ⟶ c.F.obj j :=
  c.isoBot.inv ≫ c.F.map (homOfLE bot_le)

/-- Original root maps are compatible with all original stage transitions. -/
@[reassoc]
theorem rootAtStage_map {j k : O} (g : j ⟶ k) :
    c.rootAtStage j ≫ c.F.map g = c.rootAtStage k := by
  dsimp only [rootAtStage]
  rw [Category.assoc, ← c.F.map_comp]
  rfl

/-- The original endpoint leg recovers the supplied original root arrow. -/
@[reassoc]
theorem rootAtStage_incl (j : O) : c.rootAtStage j ≫ c.incl.app j = f := by
  dsimp only [rootAtStage]
  rw [Category.assoc, (Cocone.mk Y c.incl).w]
  exact c.fac

variable {c}

/-- An actual original cell inclusion into any later original stage. -/
def Cells.toStage (a : c.Cells) (j : O) (ha : a.j < j) : B a.j a.i ⟶ c.F.obj j :=
  (c.attachCells a.j a.hj).cell a.k ≫ c.F.map (homOfLE (Order.succ_le_of_lt ha))

/-- Original cell stage maps retain every actual later transition. -/
@[reassoc]
theorem Cells.toStage_map (a : c.Cells) {j k : O} (ha : a.j < j) (g : j ⟶ k) :
    a.toStage j ha ≫ c.F.map g = a.toStage k (ha.trans_le (leOfHom g)) := by
  dsimp only [toStage, i]
  rw [Category.assoc, ← c.F.map_comp]
  rfl

/-- The original cell's endpoint inclusion is its actual later stage map. -/
@[reassoc]
theorem Cells.toStage_incl (a : c.Cells) (j : O) (ha : a.j < j) :
    a.toStage j ha ≫ c.incl.app j = a.ι := by
  dsimp only [toStage, ι, i]
  rw [Category.assoc, (Cocone.mk Y c.incl).w]

end HomotopicalAlgebra.RelativeCellComplex

namespace HomotopicalAlgebra.CellularSubcomplex

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f}
  (t : CellularSubcomplex c)

/-- A selected cell keeps the original generator codomain at the actual
subcomplex endpoint. -/
def originalCellTarget (a : t.complex.Cells) : (t.originalCell a).i.1.right ⟶ t.endpoint :=
  eqToHom (congrArg (fun z : P.toSet => z.1.right) (t.originalCell_label a).symm) ≫ a.ι

/-- Its original codomain inclusion recovers the same ambient endpoint map. -/
@[reassoc]
theorem originalCellTarget_inclusion (a : t.complex.Cells) :
    t.originalCellTarget a ≫ t.inclusion = (t.originalCell a).ι := by
  dsimp only [originalCellTarget]
  rw [Category.assoc, t.originalCell_inclusion]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- A selected cell's original generator codomain maps to every later
unchanged stage of the supplied subcomplex. -/
def originalCellAtStage (a : t.complex.Cells) (j : O) (ha : a.j < j) :
    (t.originalCell a).i.1.right ⟶ t.complex.F.obj j :=
  eqToHom (congrArg (fun z : P.toSet => z.1.right) (t.originalCell_label a).symm) ≫
    a.toStage j ha

/-- These actual original-generator stage maps retain all later transitions. -/
@[reassoc]
theorem originalCellAtStage_map (a : t.complex.Cells) {j k : O}
    (ha : a.j < j) (g : j ⟶ k) :
    t.originalCellAtStage a j ha ≫ t.complex.F.map g =
      t.originalCellAtStage a k (ha.trans_le (leOfHom g)) := by
  dsimp only [originalCellAtStage]
  rw [Category.assoc, a.toStage_map]

/-- Every selected stage retains the same original-generator endpoint map. -/
@[reassoc]
theorem originalCellAtStage_incl (a : t.complex.Cells) (j : O) (ha : a.j < j) :
    t.originalCellAtStage a j ha ≫ t.complex.incl.app j = t.originalCellTarget a := by
  dsimp only [originalCellAtStage, originalCellTarget]
  rw [Category.assoc, a.toStage_incl]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- A selected cell's actual later-stage comparison is the literal original
cell map into the same original ambient stage. -/
@[reassoc]
theorem originalCellAtStage_comparison (a : t.complex.Cells) (j : O) (ha : a.j < j) :
    t.originalCellAtStage a j ha ≫ t.comparison.app j =
      (t.originalCell a).toStage j ha := by
  dsimp only [originalCellAtStage, RelativeCellComplex.Cells.toStage,
    RelativeCellComplex.Cells.i, originalCell]
  simp only [Category.assoc]
  rw [t.comparison.naturality]
  rw [← Category.assoc ((t.complex.attachCells a.j a.hj).cell a.k), t.cell_eq]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]

end HomotopicalAlgebra.CellularSubcomplex

namespace HomotopicalAlgebra.CellularSubcomplex

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f}
  (t : CellularSubcomplex c)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The original roots retain the complete original stage comparison. -/
@[reassoc]
theorem rootAtStage_comparison (j : O) :
    t.complex.rootAtStage j ≫ t.comparison.app j = c.rootAtStage j := by
  dsimp only [RelativeCellComplex.rootAtStage]
  rw [Category.assoc, t.comparison.naturality, ← Category.assoc, t.comparison_bot]

end HomotopicalAlgebra.CellularSubcomplex
