/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex

module

public import MathlibExt.CategoryTheory.Limits.OriginalFrontPrepend
public import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.Attachments
public import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.OriginalShapes

/-!
# The original raw cells followed by the original expanded suffix

The first block is the actual raw relative cell history with its endpoint
identified with the suffix bottom. Every other block is the actual given
suffix history at that same original vertex. The normalized presentation
keeps a distinguished raw cutoff before the suffix.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe w w' ν t v u

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.TransfiniteCompositionOfShape.FrontPrepend
open CategoryTheory.SmallObject.CellularNormalization

namespace CategoryTheory.SmallObject.OriginalFrontPrependCellular

variable {C : Type u} [Category.{v} C]
  {I : Type t} {A B : I → C} (g : ∀ i, A i ⟶ B i)
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (R : OriginalInnerShape.{w'}) (K : J → OriginalInnerShape.{w'})

/-- The new bottom uses the raw order and all old outer vertices keep their original orders. -/
def shape : WithBot J → OriginalInnerShape.{w'}
  | none => R
  | some j => K j

abbrev blocks (j : WithBot J) := (shape R K j).carrier

local instance (j : WithBot J) : LinearOrder (blocks R K j) := (shape R K j).linearOrder
local instance (j : WithBot J) : OrderBot (blocks R K j) := (shape R K j).orderBot
local instance (j : WithBot J) : SuccOrder (blocks R K j) := (shape R K j).succOrder
local instance (j : WithBot J) : WellFoundedLT (blocks R K j) := (shape R K j).wellFounded
local instance : SuccOrder (Index (blocks R K)) := flatSuccOrder
local instance : WellFoundedLT (Index (blocks R K)) := lexWellFounded

variable {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{ν} (fun _ : R.carrier => g) f)
  (suffix : TransfiniteCompositionOfShape J e)

/-- Transport an actual relative cell history along its endpoint isomorphism.
The diagram and attachment records keep their precise original values. -/
def retarget {V : C} (a : Y ≅ V) :
    RelativeCellComplex.{ν} (fun _ : R.carrier => g) (f ≫ a.hom) where
  toTransfiniteCompositionOfShape :=
    raw.toTransfiniteCompositionOfShape.ofArrowIso (Arrow.isoMk (Iso.refl X) a (by
      exact Category.id_comp _))
  attachCells := raw.attachCells

/-- Retargeting retains every actual cell occurrence with its original label. -/
def retargetCells {V : C} (a : Y ≅ V) : (retarget g R raw a).Cells ≃ raw.Cells :=
  { toFun := fun i => ⟨i.j, i.hj, i.k⟩
    invFun := fun i => ⟨i.j, i.hj, i.k⟩
    left_inv := fun i => by cases i; rfl
    right_inv := fun i => by cases i; rfl }

/-- Read the original whole cell before comparing to the new endpoint. -/
theorem retarget_cells_forward {V : C} (a : Y ≅ V) (i : (retarget g R raw a).Cells) :
    i.ι = (retargetCells g R raw a i).ι ≫ a.hom :=
  (Category.assoc _ _ _).symm

/-- The only change to a whole raw cell map is its prescribed endpoint isomorphism. -/
theorem retarget_cell {V : C} (a : Y ≅ V) (i : raw.Cells) :
    ((retargetCells g R raw a).symm i).ι = i.ι ≫ a.hom :=
  (Category.assoc _ _ _).symm

def castHistory {O : Type w'} [LinearOrder O] [OrderBot O] [SuccOrder O]
    [WellFoundedLT O] {P Q : C} {a b : P ⟶ Q} (h : a = b)
    (c : RelativeCellComplex.{ν} (fun _ : O => g) a) :
    RelativeCellComplex.{ν} (fun _ : O => g) b := h ▸ c

def castCells {O : Type w'} [LinearOrder O] [OrderBot O] [SuccOrder O]
    [WellFoundedLT O] {P Q : C} {a b : P ⟶ Q} (h : a = b)
    (c : RelativeCellComplex.{ν} (fun _ : O => g) a) :
    (castHistory g h c).Cells ≃ c.Cells := by
  cases h
  exact Equiv.refl _

theorem castCells_label {O : Type w'} [LinearOrder O] [OrderBot O] [SuccOrder O]
    [WellFoundedLT O] {P Q : C} {a b : P ⟶ Q} (h : a = b)
    (c : RelativeCellComplex.{ν} (fun _ : O => g) a) (i : (castHistory g h c).Cells) :
    i.i = (castCells g h c i).i := by
  cases h
  rfl

theorem castCells_cell {O : Type w'} [LinearOrder O] [OrderBot O] [SuccOrder O]
    [WellFoundedLT O] {P Q : C} {a b : P ⟶ Q} (h : a = b)
    (c : RelativeCellComplex.{ν} (fun _ : O => g) a) (i : (castHistory g h c).Cells) :
    i.ι = eqToHom (congrArg B (castCells_label g h c i)) ≫ (castCells g h c i).ι := by
  cases h
  exact (Category.id_comp _).symm

variable (tail : ∀ j : J, RelativeCellComplex.{ν} (fun _ : (K j).carrier => g)
  (suffix.F.map (homOfLE (Order.le_succ j))))

/-- The prepended first inner history uses the original raw cells and the actual suffix bottom. -/
def first : RelativeCellComplex.{ν} (fun _ : blocks R K (⊥ : WithBot J) => g)
    ((append suffix f).F.map (homOfLE (Order.le_succ (⊥ : WithBot J)))) :=
  castHistory g (append_first suffix f).symm (retarget g R raw suffix.isoBot.symm)

/-- All inner histories on the new outer order, including both original kinds of blocks. -/
def inner : ∀ j : WithBot J, RelativeCellComplex.{ν} (fun _ : blocks R K j => g)
    ((append suffix f).F.map (homOfLE (Order.le_succ j)))
  | none => first g R K raw suffix
  | some j => castHistory g (append_suffix suffix f j).symm (tail j)

/-- The raw block's complete original cell type is unchanged. -/
def firstCells : (first g R K raw suffix).Cells ≃ raw.Cells :=
  (castCells g (append_first suffix f).symm (retarget g R raw suffix.isoBot.symm)).trans
    (retargetCells g R raw suffix.isoBot.symm)

/-- The first block retains the full raw label. -/
theorem firstCells_label (i : (first g R K raw suffix).Cells) :
    i.i = (firstCells g R K raw suffix i).i :=
  castCells_label g (append_first suffix f).symm (retarget g R raw suffix.isoBot.symm) i

/-- The whole raw cell map is retained into the actual cutoff, followed by its bottom cast. -/
theorem firstCells_cell (i : (first g R K raw suffix).Cells) :
    i.ι = eqToHom (congrArg B (firstCells_label g R K raw suffix i)) ≫
      ((firstCells g R K raw suffix i).ι ≫ suffix.isoBot.inv) := by
  let v := castCells g (append_first suffix f).symm (retarget g R raw suffix.isoBot.symm) i
  have hv := retarget_cells_forward g R raw suffix.isoBot.symm v
  exact (castCells_cell g (append_first suffix f).symm
    (retarget g R raw suffix.isoBot.symm) i).trans (congrArg (fun m => _ ≫ m) hv)

/-- At every original suffix vertex the entire original cell type survives the reindexing. -/
def suffixCells (j : J) : (inner g R K raw suffix tail (j : WithBot J)).Cells ≃ (tail j).Cells :=
  castCells g (append_suffix suffix f j).symm (tail j)

/-- Every original suffix label is unchanged. -/
theorem suffixCells_label (j : J) (i : (inner g R K raw suffix tail (j : WithBot J)).Cells) :
    i.i = (suffixCells g R K raw suffix tail j i).i :=
  castCells_label g (append_suffix suffix f j).symm (tail j) i

/-- The whole old suffix cell map is recovered with its literal label cast. -/
theorem suffixCells_cell (j : J) (i : (inner g R K raw suffix tail (j : WithBot J)).Cells) :
    i.ι = eqToHom (congrArg B (suffixCells_label g R K raw suffix tail j i)) ≫
      (suffixCells g R K raw suffix tail j i).ι :=
  castCells_cell g (append_suffix suffix f j).symm (tail j) i

variable (emptySource : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

/-- One complete original normalized relative cell history contains the raw front and suffix. -/
abbrev normalized : RelativeCellComplex.{ν} (fun _ : Index (blocks R K) => g) (f ≫ e) :=
  normalizeRelativeCells (fun _ : WithBot J => g) (append suffix f)
    (inner g R K raw suffix tail) emptySource emptyTarget hSource hTarget

variable [OrderTop R.carrier]

/-- If the original blocks have greatest vertices, so does every prepended block. -/
abbrev blockOrderTop [∀ j, OrderTop (K j).carrier] (j : WithBot J) :
    OrderTop (blocks R K j) := by
  cases j using WithBot.recBotCoe with
  | bot => exact inferInstanceAs (OrderTop R.carrier)
  | coe j => exact inferInstanceAs (OrderTop (K j).carrier)

/-- The raw cutoff is the actual greatest vertex of the first inner block. -/
abbrev cutoff : Index (blocks R K) := vertex (⊥ : WithBot J) (⊤ : R.carrier)

/-- The canonical initial suffix join has exactly the old first suffix bottom. -/
abbrev suffixBottom : Index (blocks R K) := vertex ((⊥ : J) : WithBot J) (⊥ : (K ⊥).carrier)

/-- The cutoff and the original first suffix bottom are adjacent in the normalization. -/
theorem cutoff_succ : Order.succ (cutoff R K) = suffixBottom R K := by
  have h : ¬ IsMax (⊥ : WithBot J) := not_isMax_of_lt (WithBot.bot_lt_coe (⊥ : J))
  exact flat_succ_join (K := blocks R K) (⊥ : WithBot J)
    (⊤ : R.carrier) h (isMax_top : IsMax (⊤ : R.carrier))

/-- The raw cutoff identifies with the original raw endpoint through its complete colimit. -/
def cutoffIso :
    (normalized g R K raw suffix tail emptySource emptyTarget hSource hTarget).F.obj
      (cutoff R K) ≅ Y := by
  let t := first g R K raw suffix
  have hTop : IsTerminal (⊤ : R.carrier) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  have hIso : IsIso (t.incl.app (⊤ : R.carrier)) :=
    t.isColimit.isIso_ι_app_of_isTerminal (⊤ : R.carrier) hTop
  exact (@asIso C _ _ _ (t.incl.app (⊤ : R.carrier)) hIso) ≪≫ suffix.isoBot

/-- The normalized cutoff leg is the original suffix arrow after the actual cutoff isomorphism. -/
theorem cutoffIso_hom_comp :
    (cutoffIso g R K raw suffix tail emptySource emptyTarget hSource hTarget).hom ≫ e =
      (normalized g R K raw suffix tail emptySource emptyTarget hSource hTarget).incl.app
        (cutoff R K) := by
  let t := first g R K raw suffix
  have h := congrArg (fun m => suffix.isoBot.hom ≫ m) suffix.fac.symm
  have he : suffix.isoBot.hom ≫ e = suffix.incl.app ⊥ := by
    exact h.trans (by rw [Iso.hom_inv_id_assoc])
  have hIn := normalizedPresentation_incl (append suffix f)
    (innerPresentations (fun _ : WithBot J => g) (append suffix f)
      (inner g R K raw suffix tail)) (⊥ : WithBot J) (⊤ : R.carrier)
  change (t.incl.app (⊤ : R.carrier) ≫ suffix.isoBot.hom) ≫ e = _
  have cut := congrArg (fun m => t.incl.app (⊤ : R.carrier) ≫ m) he
  exact (Category.assoc _ _ _).trans (cut.trans hIn.symm)

end CategoryTheory.SmallObject.OriginalFrontPrependCellular
