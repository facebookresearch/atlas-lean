/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.CategoryTheory.SmallObject.RelativeSourceSmallness
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
public import Mathlib.Order.SuccPred.Limit

/-!
# Compactness for presented relative cell complexes

A cellular subcomplex retains actual occurrences, labels, stages and maps from the given
relative cell presentation. A map from a compact object factors through a subcomplex
with a uniformly bounded number of cells. Smallness asks for preservation by the
source Hom on the original sufficiently long regular chains. See Hirschhorn,
*Model Categories and Their Localizations*, Definitions 10.8.1 and 12.1.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory Limits MorphismProperty Opposite

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- A genuine subcomplex on the unchanged original ordinal presentation.
The cell embeddings select occurrences from each original attaching cofan. -/
structure CellularSubcomplex {P : MorphismProperty C}
    {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
    {X Y : C} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f) where
  /-- The endpoint of the subcomplex on the original ordinal presentation. -/
  endpoint : C
  /-- The composite from the original source to the subcomplex endpoint. -/
  hom : X ⟶ endpoint
  /-- The inclusion from the subcomplex endpoint into the original endpoint. -/
  inclusion : endpoint ⟶ Y
  /-- The relative cell complex presenting the
  subcomplex on the same ordinal and generating arrows. -/
  complex : RelativeCellComplex.{w} (fun _ : O => P.homFamily) hom
  /-- The natural comparison from the subcomplex diagram to the original cell diagram. -/
  comparison : complex.F ⟶ c.F
  comparison_bot : complex.isoBot.inv ≫ comparison.app ⊥ = c.isoBot.inv
  comparison_endpoint (j : O) :
    complex.incl.app j ≫ inclusion = comparison.app j ≫ c.incl.app j
  /-- The embedding selecting subcomplex cell occurrences from each original attaching cofan. -/
  cellIndex (j : O) (hj : ¬ IsMax j) :
    (complex.attachCells j hj).ι ↪ (c.attachCells j hj).ι
  label_eq (j : O) (hj : ¬ IsMax j) (k : (complex.attachCells j hj).ι) :
    (complex.attachCells j hj).π k = (c.attachCells j hj).π (cellIndex j hj k)
  cell_eq (j : O) (hj : ¬ IsMax j) (k : (complex.attachCells j hj).ι) :
    (complex.attachCells j hj).cell k ≫ comparison.app (Order.succ j) =
      eqToHom (congrArg (fun p : P.toSet => p.1.right) (label_eq j hj k)) ≫
        (c.attachCells j hj).cell (cellIndex j hj k)

namespace CellularSubcomplex

variable {P : MorphismProperty C}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f}

/-- The full original complex is its own subcomplex with all original maps. -/
def full (c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f) :
    CellularSubcomplex c where
  endpoint := Y
  hom := f
  inclusion := 𝟙 Y
  complex := c
  comparison := 𝟙 c.F
  comparison_bot := by simp
  comparison_endpoint j := by simp
  cellIndex _ _ := Function.Embedding.refl _
  label_eq _ _ _ := rfl
  cell_eq j hj k := by
    change (c.attachCells j hj).cell k ≫ 𝟙 _ = 𝟙 _ ≫ (c.attachCells j hj).cell k
    simp

variable (t : CellularSubcomplex c)

/-- Both original root and endpoint maps recover the same supplied arrow. -/
@[reassoc]
theorem fac : t.hom ≫ t.inclusion = f := by
  rw [← t.complex.fac, Category.assoc, t.comparison_endpoint,
    ← Category.assoc, t.comparison_bot, c.fac]

/-- Every selected occurrence remains at its original ordinal stage. -/
def originalCell (a : t.complex.Cells) : c.Cells where
  j := a.j
  hj := a.hj
  k := t.cellIndex a.j a.hj a.k

/-- Selection preserves the actual original generator, rather than its class. -/
theorem originalCell_label (a : t.complex.Cells) :
    a.i = (t.originalCell a).i := t.label_eq a.j a.hj a.k

/-- Each original cell inclusion is recovered by the same endpoint comparison. -/
@[reassoc]
theorem originalCell_inclusion (a : t.complex.Cells) :
    a.ι ≫ t.inclusion =
      eqToHom (congrArg (fun p : P.toSet => p.1.right) (t.originalCell_label a)) ≫
        (t.originalCell a).ι := by
  dsimp only [RelativeCellComplex.Cells.ι, RelativeCellComplex.Cells.i, originalCell]
  rw [Category.assoc, t.comparison_endpoint, ← Category.assoc,
    t.cell_eq, Category.assoc]

/-- The genuine selected occurrences inject into all original occurrences. -/
def cellEmbedding : t.complex.Cells ↪ c.Cells := by
  let e₁ : t.complex.Cells ≃ Σ a : {j : O // ¬ IsMax j},
      (t.complex.attachCells a.1 a.2).ι :=
    { toFun a := ⟨⟨a.j, a.hj⟩, a.k⟩
      invFun a := ⟨a.1.1, a.1.2, a.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let e₂ : c.Cells ≃ Σ a : {j : O // ¬ IsMax j},
      (c.attachCells a.1 a.2).ι :=
    { toFun a := ⟨⟨a.j, a.hj⟩, a.k⟩
      invFun a := ⟨a.1.1, a.1.2, a.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact e₁.toEmbedding.trans
    ((Function.Embedding.sigmaMap (Function.Embedding.refl _)
      (fun a => t.cellIndex a.1 a.2)).trans e₂.symm.toEmbedding)

/-- The same occurrence injection bounds the actual subcomplex size. -/
theorem cells_cardinal_le : Cardinal.mk t.complex.Cells ≤ Cardinal.mk c.Cells :=
  Cardinal.mk_le_of_injective t.cellEmbedding.injective

end CellularSubcomplex

/-- Relative compactness at one bound on every original presented cell chain. -/
def IsCellularCompactAt (P : MorphismProperty C) (A : C) (γ : Cardinal.{w}) : Prop :=
  ∀ (O : Type w) [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
    (X Y : C) (f : X ⟶ Y)
    (c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f) (g : A ⟶ Y),
    ∃ (t : CellularSubcomplex c),
      Cardinal.mk t.complex.Cells ≤ γ ∧ ∃ h : A ⟶ t.endpoint, h ≫ t.inclusion = g

/-- Compactness relative to the actual chosen generating family. -/
def IsCellularCompact (P : MorphismProperty C) (A : C) : Prop :=
  ∃ γ : Cardinal.{w}, IsCellularCompactAt P A γ

namespace IsCellularCompactAt

variable {P : MorphismProperty C} {A B : C} {γ δ : Cardinal.{w}}

/-- Enlarging a bound keeps the original cell presentation and comparison maps. -/
theorem mono (h : IsCellularCompactAt P A γ) (hγδ : γ ≤ δ) :
    IsCellularCompactAt P A δ := by
  intro O _ _ _ _ X Y f c g
  obtain ⟨t, ht, k, hk⟩ := h O X Y f c g
  exact ⟨t, ht.trans hγδ, k, hk⟩

/-- Retracts preserve the same bound and every original endpoint comparison. -/
theorem of_retract (h : IsCellularCompactAt P A γ)
    (i : B ⟶ A) (r : A ⟶ B) (hir : i ≫ r = 𝟙 B) :
    IsCellularCompactAt P B γ := by
  intro O _ _ _ _ X Y f c g
  obtain ⟨t, ht, k, hk⟩ := h O X Y f c (r ≫ g)
  refine ⟨t, ht, i ≫ k, ?_⟩
  rw [Category.assoc, hk, ← Category.assoc, hir, Category.id_comp]

end IsCellularCompactAt

/-- The original source Hom preserves every sufficiently long regular chain
of relative `P`-cell maps; neither the original ordinal nor the cocone changes. -/
def IsUniformlySmallRelativeTo (P : MorphismProperty C) (A : C) : Prop :=
  ∃ β : Cardinal.{w},
    ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType], β < κ →
      ∀ (F : κ.ord.ToType ⥤ C) [F.IsWellOrderContinuous],
        (∀ j : κ.ord.ToType, ¬ IsMax j →
          SmallObject.relativeCellMaps.{w} P
            (F.map (homOfLE (Order.le_succ j)))) →
        PreservesColimit F (coyoneda.obj (op A))

end HomotopicalAlgebra
