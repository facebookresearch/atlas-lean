/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalPrependedCutoffCells
public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalClosedPrefixOccurrences
public import MathlibExt.CategoryTheory.SmallObject.NormalizedOriginalCellIntoBlock

/-!
# The closed prefix of the prepended original history

The named closed prefix of the chosen normalized history carries exactly the
whole raw occurrences. Its common root map is compared with the actual raw
arrow at the cutoff, without composing with or cancelling the suffix arrow.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open TransfiniteCompositionOfShape.FrontPrepend

namespace HomotopicalAlgebra.CellularOriginalPrependedClosedPrefix

open CellularOriginalPrependedCutoffCells EffectiveCellularSubcomplexExtension

universe w v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {L J : Type w} [LinearOrder L] [OrderBot L] [SuccOrder L] [WellFoundedLT L]
  [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (K : J → OriginalInnerShape.{w})
  {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{w} (fun _ : L => d.I.homFamily) f)
  (suffix : TransfiniteCompositionOfShape J e)
  (tail : ∀ j : J, RelativeCellComplex.{w} (fun _ : (K j).carrier => d.I.homFamily)
    (suffix.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local instance (j : WithBot J) : LinearOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).linearOrder
local instance (j : WithBot J) : OrderBot (O (L := L) K j) :=
  (shape (R (L := L)) K j).orderBot
local instance (j : WithBot J) : SuccOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).succOrder
local instance (j : WithBot J) : WellFoundedLT (O (L := L) K j) :=
  (shape (R (L := L)) K j).wellFounded
local instance : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
local instance : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
local instance : OrderTop (R (L := L)).carrier := inferInstanceAs (OrderTop (WithTop L))

local notation "N" => history d.I K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "x" => rawCutoff (L := L) K
local notation "E" => cells d.I K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "Q" => prefixComplex d N x

/-- The actual cutoff chart uses the completed raw block in the given normalized history. -/
abbrev chart := cutoffIso d.I.homFamily (R (L := L)) K
  (rawComplete d.I raw emptySource emptyTarget hSource hTarget) suffix tail
  emptySource emptyTarget hSource hTarget

/-- The named closed prefix has exactly the original whole raw occurrences. -/
def rawCellsEquiv : raw.Cells ≃ (Q).Cells :=
  ((Equiv.ofInjective E (E).injective).trans
    (Equiv.subtypeEquivRight (mem_cells d.I K raw suffix tail
      emptySource emptyTarget hSource hTarget))).trans
      (OriginalClosedPrefixOccurrences.occurrenceEquiv d N x).symm

local notation "T" => rawCellsEquiv d K raw suffix tail emptySource emptyTarget hSource hTarget

/-- The prefix occurrence reads back to the same ambient occurrence of the raw cell. -/
theorem rawCellsEquiv_ambient (a : raw.Cells) :
    (OriginalClosedPrefixOccurrences.occurrenceEquiv d N x (T a)).1 = E a := by
  let ep := OriginalClosedPrefixOccurrences.occurrenceEquiv d N x
  let er := Equiv.ofInjective E (E).injective
  let es := Equiv.subtypeEquivRight (mem_cells d.I K raw suffix tail
    emptySource emptyTarget hSource hTarget)
  exact congrArg Subtype.val (ep.apply_symm_apply (es (er a)))

/-- Generator labels read back at the actual closed prefix. -/
theorem rawCellsEquiv_label (a : raw.Cells) : (T a).i = a.i :=
  (OriginalClosedPrefixOccurrences.label d N x (T a)).symm.trans
    ((congrArg (fun z : (N).Cells => z.i)
      (rawCellsEquiv_ambient d K raw suffix tail emptySource emptyTarget hSource hTarget a)).trans
        (label d.I K raw suffix tail emptySource emptyTarget hSource hTarget a))

/-- Compare the root of the actual prefix directly with the supplied raw arrow. -/
theorem rootAtCut :
    ((Q).isoBot.inv ≫ (Q).incl.app ⊥) ≫
      (chart d K raw suffix tail emptySource emptyTarget hSource hTarget).hom = f := by
  let complete := rawComplete d.I raw emptySource emptyTarget hSource hTarget
  let firstBlock := first d.I.homFamily (R (L := L)) K complete suffix
  let histories := inner d.I.homFamily (R (L := L)) K complete suffix tail
  let F := (append suffix f).F
  let step : (⊥ : WithTop L) ⟶ (⊤ : WithTop L) := homOfLE le_top
  have hStep := diagram_inner_map F (innerPresentations (fun _ : WithBot J => d.I.homFamily)
    (append suffix f) histories) (⊥ : WithBot J) (le_top : (⊥ : WithTop L) ≤ ⊤)
  have hLeg := firstBlock.incl.naturality step
  change firstBlock.F.map step ≫ firstBlock.incl.app (⊤ : WithTop L) =
    firstBlock.incl.app (⊥ : WithTop L) ≫ 𝟙 (suffix.F.obj ⊥) at hLeg
  have hFirst := firstBlock.fac.trans (append_first suffix f)
  have hBot : (N).isoBot.inv = firstBlock.isoBot.inv := Category.id_comp _
  let edge := homOfLE (bot_le : (⊥ : Index (O (L := L) K)) ≤ x)
  have hStep' : (N).F.map edge = firstBlock.F.map step := hStep
  let m := firstBlock.F.map step
  let bottom := firstBlock.isoBot.inv
  let topLeg := firstBlock.incl.app (⊤ : WithTop L)
  let endpointLeg := suffix.isoBot.hom
  have hChart : (chart d K raw suffix tail emptySource emptyTarget hSource hTarget).hom =
    topLeg ≫ endpointLeg := rfl
  have hRoot : (Q).isoBot.inv ≫ (Q).incl.app ⊥ = bottom ≫ m :=
    (Q).fac.trans (congrArg₂ (· ≫ ·) hBot hStep')
  have hFirst' : (bottom ≫ m) ≫ topLeg = f ≫ suffix.isoBot.inv :=
    (Category.assoc bottom m topLeg).trans
      ((congrArg (fun a => bottom ≫ a) (hLeg.trans (Category.comp_id _))).trans hFirst)
  have step₁ := congrArg₂ (· ≫ ·) hRoot hChart
  have step₂ := (Category.assoc (bottom ≫ m) topLeg endpointLeg).symm
  have step₃ := congrArg (fun a => a ≫ endpointLeg) hFirst'
  have step₄ : (f ≫ suffix.isoBot.inv) ≫ endpointLeg = f :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => f ≫ m) suffix.isoBot.inv_hom_id).trans (Category.comp_id f))
  exact step₁.trans (step₂.trans (step₃.trans step₄))

/-- The original raw cell has its exact map into the named cutoff, before the suffix. -/
theorem cellAtCut (a : raw.Cells) :
    (T a).ι ≫ (chart d K raw suffix tail emptySource emptyTarget hSource hTarget).hom =
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawCellsEquiv_label d K raw suffix tail emptySource emptyTarget hSource hTarget a)) ≫
        a.ι := by
  let complete := rawComplete d.I raw emptySource emptyTarget hSource hTarget
  let firstBlock := first d.I.homFamily (R (L := L)) K complete suffix
  let histories := innerHistory d.I K raw suffix tail emptySource emptyTarget hSource hTarget
  let b := rawUsed d.I K raw suffix tail emptySource emptyTarget hSource hTarget a
  let picked := (E) a
  let prefixCell := T a
  have before : picked.j < x :=
    (mem_cells d.I K raw suffix tail emptySource emptyTarget hSource hTarget picked).1 ⟨a, rfl⟩
  let edge := homOfLE (Order.succ_le_of_lt before)
  let stageAfter : WithTop L := Order.succ b.2.j
  have upper : stageAfter ≤ (⊤ : WithTop L) := le_top
  let last := homOfLE upper
  let p₀ := OriginalOutsideNormalizationReadbacks.inverse_label d.I.homFamily
    (append suffix f) histories emptySource emptyTarget hSource hTarget b
  let obj (i : d.I.toSet) := i.1.right
  let cast₀ := eqToHom (congrArg obj p₀)
  let innerCell := (firstBlock.attachCells b.2.j b.2.hj).cell b.2.k
  have hNormalized := NormalizedOriginalCellIntoBlock.inverseCellIntoBlock d.I.homFamily
    (append suffix f) histories emptySource emptyTarget hSource hTarget b.1 b.2
      (⊤ : WithTop L) upper edge
  have hPrefix : prefixCell.ι = ((N).attachCells picked.j picked.hj).cell picked.k ≫
      (N).F.map edge := OriginalClosedPrefixOccurrences.cellAtCut d N x prefixCell
  have hAt : prefixCell.ι = cast₀ ≫ innerCell ≫ firstBlock.F.map last :=
    hPrefix.trans hNormalized
  let topLeg := firstBlock.incl.app (⊤ : WithTop L)
  let endpointLeg := suffix.isoBot.hom
  have hLeg := firstBlock.incl.naturality last
  change firstBlock.F.map last ≫ topLeg = firstBlock.incl.app (Order.succ b.2.j) ≫
    𝟙 (suffix.F.obj ⊥) at hLeg
  have hIncl := hLeg.trans (Category.comp_id _)
  let eqv := firstCells d.I.homFamily (R (L := L)) K complete suffix
  let completedCell := eqv b.2
  let cast₁ := eqToHom (congrArg obj
    (firstCells_label d.I.homFamily (R (L := L)) K complete suffix b.2))
  let original := CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop.occurrenceEquiv
    d.I.homFamily raw emptySource emptyTarget hSource hTarget
  have hPicked : completedCell = original a := eqv.apply_symm_apply _
  let label₂ := (congrArg (fun z : complete.Cells => z.i) hPicked).trans
    (CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop.occurrenceEquiv_label
      d.I.homFamily raw emptySource emptyTarget hSource hTarget a)
  let cast₂ := eqToHom (congrArg obj label₂)
  have hCompleted : completedCell.ι = cast₂ ≫ a.ι := by
    have transport (v : complete.Cells) (hv : v = original a) :
        v.ι = eqToHom (congrArg obj ((congrArg (fun z : complete.Cells => z.i) hv).trans
          (CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop.occurrenceEquiv_label
            d.I.homFamily raw emptySource emptyTarget hSource hTarget a))) ≫ a.ι := by
      subst v
      exact CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop.occurrenceEquiv_cell
        d.I.homFamily raw emptySource emptyTarget hSource hTarget a
    exact transport completedCell hPicked
  have hFirst : b.2.ι = cast₁ ≫ completedCell.ι ≫ suffix.isoBot.inv :=
    firstCells_cell d.I.homFamily (R (L := L)) K complete suffix b.2
  let finalCast := eqToHom (congrArg obj
    (rawCellsEquiv_label d K raw suffix tail emptySource emptyTarget hSource hTarget a))
  have hCasts : (cast₀ ≫ cast₁) ≫ cast₂ = finalCast :=
    (congrArg (fun m => m ≫ cast₂) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have hChart : (chart d K raw suffix tail emptySource emptyTarget hSource hTarget).hom =
      topLeg ≫ endpointLeg := rfl
  have hFocus : (cast₀ ≫ innerCell ≫ firstBlock.F.map last) ≫ topLeg = cast₀ ≫ b.2.ι := by
    refine (Category.assoc _ _ _).trans (congrArg (fun m => cast₀ ≫ m) ?_)
    exact (Category.assoc _ _ _).trans (congrArg (fun m => innerCell ≫ m) hIncl)
  have hRetarget : b.2.ι ≫ endpointLeg = cast₁ ≫ cast₂ ≫ a.ι := by
    rw [hFirst, hCompleted]
    let back := suffix.isoBot.inv
    have cancel : (a.ι ≫ back) ≫ endpointLeg = a.ι :=
      (Category.assoc a.ι back endpointLeg).trans
        ((congrArg (fun m => a.ι ≫ m) suffix.isoBot.inv_hom_id).trans (Category.comp_id _))
    have innerCancel : (cast₂ ≫ (a.ι ≫ back)) ≫ endpointLeg = cast₂ ≫ a.ι :=
      (Category.assoc cast₂ (a.ι ≫ back) endpointLeg).trans
        (congrArg (fun m => cast₂ ≫ m) cancel)
    have reassoc := congrArg (fun m => (cast₁ ≫ m) ≫ endpointLeg)
      (Category.assoc cast₂ a.ι back)
    exact reassoc.trans ((Category.assoc cast₁ (cast₂ ≫ (a.ι ≫ back)) endpointLeg).trans
      (congrArg (fun m => cast₁ ≫ m) innerCancel))
  have hFinal : cast₀ ≫ cast₁ ≫ cast₂ ≫ a.ι = finalCast ≫ a.ι :=
    ((Category.assoc cast₀ cast₁ (cast₂ ≫ a.ι)).symm.trans
      (Category.assoc (cast₀ ≫ cast₁) cast₂ a.ι).symm).trans (congrArg (· ≫ a.ι) hCasts)
  exact (congrArg₂ (· ≫ ·) hAt hChart).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ endpointLeg) hFocus).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun m => cast₀ ≫ m) hRetarget).trans hFinal))))

end HomotopicalAlgebra.CellularOriginalPrependedClosedPrefix
