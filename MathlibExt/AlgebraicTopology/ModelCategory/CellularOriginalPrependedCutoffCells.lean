/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex

module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopCellMaps
public import MathlibExt.CategoryTheory.SmallObject.OriginalFrontPrependCellular
public import MathlibExt.CategoryTheory.SmallObject.OriginalOutsideNormalizationReadbacks
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularSource

/-!
# Original cells of the prepended raw cutoff

The raw cells are exactly the normalized cells strictly before the actual
cutoff. The equivalence preserves each whole generating label and its
codomain map through the actual cutoff isomorphism.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe w v u

open CategoryTheory Limits
open CategoryTheory.SmallObject
open CategoryTheory.SmallObject.CellularNormalization
open CategoryTheory.TransfiniteCompositionOfShape.FrontPrepend
open CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
open OriginalFrontPrependCellular

namespace HomotopicalAlgebra.CellularOriginalPrependedCutoffCells

variable {C : Type u} [Category.{v} C]
  (P : MorphismProperty C)
  {L J : Type w} [LinearOrder L] [OrderBot L] [SuccOrder L] [WellFoundedLT L]
  [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (K : J → OriginalInnerShape.{w})

/-- The raw block completes the original raw order at its actual endpoint. -/
abbrev rawShape : OriginalInnerShape.{w} where
  carrier := WithTop L
  linearOrder := inferInstance
  orderBot := inferInstance
  succOrder := inferInstance
  wellFounded := inferInstance

abbrev R := rawShape (L := L)

local instance : OrderTop (R (L := L)).carrier := inferInstanceAs (OrderTop (WithTop L))
abbrev O := blocks (R (L := L)) K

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

variable {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{w} (fun _ : L => P.homFamily) f)
  (suffix : TransfiniteCompositionOfShape J e)
  (tail : ∀ j : J, RelativeCellComplex.{w} (fun _ : (K j).carrier => P.homFamily)
    (suffix.F.map (homOfLE (Order.le_succ j))))
  (emptySource : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

abbrev rawComplete := complete P.homFamily raw
  emptySource emptyTarget hSource hTarget
abbrev Eraw := (occurrenceEquiv P.homFamily raw
  emptySource emptyTarget hSource hTarget).symm
abbrev outer := append suffix f
abbrev innerHistory :=
  inner P.homFamily (R (L := L)) K (rawComplete P raw emptySource emptyTarget hSource hTarget)
    suffix tail
abbrev Efirst :=
  firstCells P.homFamily (R (L := L)) K
    (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix

/-- The complete normalized history over the actual raw root. -/
abbrev history :=
  normalized P.homFamily (R (L := L)) K
    (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix tail
    emptySource emptyTarget hSource hTarget

/-- The original raw cutoff in the complete normalized order. -/
abbrev rawCutoff := cutoff (R (L := L)) K

abbrev E :=
  NormalizedOriginalOccurrenceEquiv.occurrenceEquiv P.homFamily (outer (f := f) suffix)
    (innerHistory P K raw suffix tail emptySource emptyTarget hSource hTarget)
    emptySource emptyTarget hSource hTarget

abbrev full := history P K raw suffix tail emptySource emptyTarget hSource hTarget

local notation "N" => full P K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "F" => E P K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "A" => Eraw P raw emptySource emptyTarget hSource hTarget
local notation "B" => Efirst P K raw suffix emptySource emptyTarget hSource hTarget
local notation "I" => innerHistory P K raw suffix tail emptySource emptyTarget hSource hTarget

private theorem before_iff_outer_bot (b : (N).Cells) :
    b.j < rawCutoff (L := L) K ↔ (F b).1 = (⊥ : WithBot J) := by
  let x := ofLex b.j
  have hx : b.j = vertex x.1 x.2 := rfl
  have hmax : ¬ IsMax x.2 :=
    CellTrace.normalizedCell_inner_notMax (fun _ => P.homFamily) (outer (f := f) suffix)
      I emptySource emptyTarget hSource hTarget b
  change b.j < rawCutoff (L := L) K ↔ x.1 = (⊥ : WithBot J)
  rw [hx]
  rcases x with ⟨j, k⟩
  cases j using WithBot.recBotCoe with
  | bot =>
    change vertex (⊥ : WithBot J) (k : WithTop L) < rawCutoff (L := L) K ↔
      (⊥ : WithBot J) = ⊥
    change ¬ IsMax k at hmax
    have hk : (k : WithTop L) < (⊤ : WithTop L) := by
      cases k using WithTop.recTopCoe with
      | top => exact (hmax (isMax_top : IsMax (⊤ : WithTop L))).elim
      | coe k => exact WithTop.coe_lt_top k
    exact ⟨fun _ => rfl, fun _ => Sigma.Lex.right _ _ hk⟩
  | coe j =>
    have hj : (⊥ : WithBot J) < (j : WithBot J) := WithBot.bot_lt_coe j
    have hlt : rawCutoff (L := L) K < vertex (j : WithBot J) k := Sigma.Lex.left _ _ hj
    exact ⟨fun h => (hlt.asymm h).elim, fun h => (hj.ne h.symm).elim⟩

def rawUsed (a : raw.Cells) : Σ j : WithBot J, (I j).Cells :=
  ⟨⊥, (B).symm ((A).symm a)⟩

/-- Every original raw occurrence embeds before the actual cutoff. -/
def cells : raw.Cells ↪ (N).Cells where
  toFun a := (F).symm (rawUsed P K raw suffix tail emptySource emptyTarget hSource hTarget a)
  inj' a b h := by
    have he := (F).symm.injective h
    have he' := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    exact (A).symm.injective ((B).symm.injective he')

/-- The range consists of every actual original cell of the prefix. -/
theorem mem_cells (b : (N).Cells) :
    b ∈ Set.range (cells P K raw suffix tail emptySource emptyTarget hSource hTarget) ↔
      b.j < rawCutoff (L := L) K := by
  rw [before_iff_outer_bot P K raw suffix tail emptySource emptyTarget hSource hTarget b]
  constructor
  · rintro ⟨a, rfl⟩
    exact congrArg Sigma.fst ((F).apply_symm_apply
      (rawUsed P K raw suffix tail emptySource emptyTarget hSource hTarget a))
  · intro hb
    rcases h₁ : F b with ⟨j, a⟩
    have hj : j = (⊥ : WithBot J) := (congrArg Sigma.fst h₁).symm.trans hb
    subst j
    refine ⟨(A) ((B) a), (F).injective ?_⟩
    change (F) ((F).symm
      (rawUsed P K raw suffix tail emptySource emptyTarget hSource hTarget ((A) ((B) a)))) = F b
    rw [(F).apply_symm_apply, h₁]
    exact congrArg (Sigma.mk (⊥ : WithBot J))
      ((congrArg (B).symm ((A).symm_apply_apply ((B) a))).trans ((B).symm_apply_apply a))

private theorem first_label (a : raw.Cells) :
    ((B).symm ((A).symm a)).i = ((A).symm a).i :=
  (firstCells_label P.homFamily (R (L := L)) K
    (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix
    ((B).symm ((A).symm a))).trans
      (congrArg (fun b => b.i) ((B).apply_symm_apply ((A).symm a)))

/-- The prefix embedding retains the complete original generator label. -/
theorem label (a : raw.Cells) :
    (cells P K raw suffix tail emptySource emptyTarget hSource hTarget a).i = a.i :=
  (OriginalOutsideNormalizationReadbacks.inverse_label P.homFamily (outer (f := f) suffix)
    I emptySource emptyTarget hSource hTarget
    (rawUsed P K raw suffix tail emptySource emptyTarget hSource hTarget a)).trans
      ((first_label P K raw suffix emptySource emptyTarget hSource hTarget a).trans
        (occurrenceEquiv_label P.homFamily raw
          emptySource emptyTarget hSource hTarget a))

private theorem rawInnerCell (a : raw.Cells) :
    ((B).symm ((A).symm a)).ι =
      eqToHom (congrArg (fun i : P.toSet => i.1.right)
        (first_label P K raw suffix emptySource emptyTarget hSource hTarget a)) ≫
          (((A).symm a).ι ≫ suffix.isoBot.inv) := by
  let z := (B).symm ((A).symm a)
  have h := firstCells_cell P.homFamily (R (L := L)) K
    (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix z
  have he : (B) z = (A).symm a := (B).apply_symm_apply _
  have aux (k : (rawComplete P raw emptySource emptyTarget hSource hTarget).Cells)
      (hk : (B) z = k) :
      z.ι = eqToHom (congrArg (fun i : P.toSet => i.1.right)
        ((firstCells_label P.homFamily (R (L := L)) K
          (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix z).trans
            (congrArg (fun a => a.i) hk))) ≫ (k.ι ≫ suffix.isoBot.inv) := by
    cases hk
    exact h
  exact aux _ he

/-- The complete ambient map of each embedded cell is the original raw cell map
followed by the original suffix, with its literal label cast. -/
theorem cell (a : raw.Cells) :
    (cells P K raw suffix tail emptySource emptyTarget hSource hTarget a).ι =
      eqToHom (congrArg (fun i : P.toSet => i.1.right)
        (label P K raw suffix tail emptySource emptyTarget hSource hTarget a)) ≫ a.ι ≫ e := by
  let b := rawUsed P K raw suffix tail emptySource emptyTarget hSource hTarget a
  have he := OriginalOutsideNormalizationReadbacks.inverse_cell P.homFamily
    (outer (f := f) suffix) I emptySource emptyTarget hSource hTarget b
  have hcut : (outer (f := f) suffix).incl.app (Order.succ b.1) = suffix.incl.app ⊥ := by
    change (outer (f := f) suffix).incl.app ((⊥ : J) : WithBot J) = _
    exact append_incl suffix f ⊥
  have h₁ := rawInnerCell P K raw suffix emptySource emptyTarget hSource hTarget a
  have h₂ := occurrenceEquiv_cell P.homFamily raw
    emptySource emptyTarget hSource hTarget a
  have h₃ : suffix.isoBot.inv ≫ suffix.incl.app ⊥ = e := suffix.fac
  let obj (i : P.toSet) := i.1.right
  let c₀ := eqToHom (congrArg obj (OriginalOutsideNormalizationReadbacks.inverse_label
    P.homFamily (outer (f := f) suffix) I emptySource emptyTarget hSource hTarget b))
  let c₁ := eqToHom (congrArg obj
    (first_label P K raw suffix emptySource emptyTarget hSource hTarget a))
  let c₂ := eqToHom (congrArg obj (occurrenceEquiv_label P.homFamily
    raw emptySource emptyTarget hSource hTarget a))
  let c := eqToHom (congrArg obj
    (label P K raw suffix tail emptySource emptyTarget hSource hTarget a))
  have hc : (c₀ ≫ c₁) ≫ c₂ = c :=
    (congrArg (fun m => m ≫ c₂) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  change ((F).symm b).ι = c ≫ a.ι ≫ e
  have hFull : ((F).symm b).ι =
      c₀ ≫ ((B).symm ((A).symm a)).ι ≫ suffix.incl.app ⊥ := by
    rw [← hcut]
    exact he
  calc
    _ = c₀ ≫ ((B).symm ((A).symm a)).ι ≫ suffix.incl.app ⊥ := hFull
    _ = c₀ ≫ (c₁ ≫ (((A).symm a).ι ≫ suffix.isoBot.inv)) ≫ suffix.incl.app ⊥ :=
      congrArg (fun q => c₀ ≫ q ≫ suffix.incl.app ⊥) h₁
    _ = ((c₀ ≫ c₁) ≫ c₂) ≫ a.ι ≫ (suffix.isoBot.inv ≫ suffix.incl.app ⊥) := by
      have h₂' : ((A).symm a).ι = c₂ ≫ a.ι := h₂
      rw [h₂']
      let u := suffix.isoBot.inv
      let v := suffix.incl.app ⊥
      let q := a.ι
      change c₀ ≫ ((c₁ ≫ ((c₂ ≫ q) ≫ u)) ≫ v) = ((c₀ ≫ c₁) ≫ c₂) ≫ (q ≫ (u ≫ v))
      have p₁ := congrArg (fun z => c₀ ≫ z) (Category.assoc c₁ ((c₂ ≫ q) ≫ u) v)
      have p₂ := congrArg (fun z => c₀ ≫ c₁ ≫ z) (Category.assoc (c₂ ≫ q) u v)
      have p₃ := congrArg (fun z => c₀ ≫ c₁ ≫ z) (Category.assoc c₂ q (u ≫ v))
      exact p₁.trans (p₂.trans (p₃.trans ((Category.assoc c₀ c₁ _).symm.trans
        (Category.assoc (c₀ ≫ c₁) c₂ _).symm)))
    _ = _ := by
      rw [hc, h₃]
      rfl

/-- The actual raw endpoint map into the selected cutoff is the colimit isomorphism. -/
abbrev cutoffMap :=
  (cutoffIso P.homFamily (R (L := L)) K
    (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix tail
    emptySource emptyTarget hSource hTarget).inv

/-- Through the normalized cutoff, the whole original endpoint map is unchanged. -/
theorem cutoffMap_comp : cutoffMap P K raw suffix tail emptySource emptyTarget hSource hTarget ≫
    (N).incl.app (rawCutoff (L := L) K) = e := by
  let i := cutoffIso P.homFamily (R (L := L)) K
    (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix tail
    emptySource emptyTarget hSource hTarget
  have hi : i.hom ≫ e = (N).incl.app (rawCutoff (L := L) K) :=
    cutoffIso_hom_comp P.homFamily (R (L := L)) K
      (rawComplete P raw emptySource emptyTarget hSource hTarget) suffix tail
      emptySource emptyTarget hSource hTarget
  change i.inv ≫ (N).incl.app (rawCutoff (L := L) K) = e
  rw [← hi, Iso.inv_hom_id_assoc]

/-- The literal original root is retained across the cutoff. -/
theorem root_leg :
    f ≫ (cutoffMap P K raw suffix tail emptySource emptyTarget hSource hTarget ≫
      (N).incl.app (rawCutoff (L := L) K)) = f ≫ e :=
  congrArg (fun k => f ≫ k)
    (cutoffMap_comp P K raw suffix tail emptySource emptyTarget hSource hTarget)

/-- In the orientation used for a raw-to-ambient match, this is the whole original cell map. -/
theorem cutoff_cell (a : raw.Cells) :
    a.ι ≫ (cutoffMap P K raw suffix tail emptySource emptyTarget hSource hTarget ≫
      (N).incl.app (rawCutoff (L := L) K)) =
        eqToHom (congrArg (fun i : P.toSet => i.1.right)
          (label P K raw suffix tail emptySource emptyTarget hSource hTarget a).symm) ≫
            (cells P K raw suffix tail emptySource emptyTarget hSource hTarget a).ι := by
  let h := congrArg (fun i : P.toSet => i.1.right)
    (label P K raw suffix tail emptySource emptyTarget hSource hTarget a)
  have hc : eqToHom h.symm ≫ eqToHom h = 𝟙 _ := by
    rw [eqToHom_trans]
    rfl
  rw [cutoffMap_comp, cell]
  change a.ι ≫ e = eqToHom h.symm ≫ eqToHom h ≫ a.ι ≫ e
  rw [← Category.assoc (eqToHom h.symm) (eqToHom h), hc, Category.id_comp]

end HomotopicalAlgebra.CellularOriginalPrependedCutoffCells
