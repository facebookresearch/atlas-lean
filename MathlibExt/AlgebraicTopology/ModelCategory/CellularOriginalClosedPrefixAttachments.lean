/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixDiagram

/-!
# Original cofans of the closed first block

The named prefix uses the chosen source and target cofans of the completed
raw history. At a nonmaximal vertex of the completed order, prefixing,
normalization, and retargeting change only the stage arrows. Both cofan
points, all injections, and the original coproduct map are retained.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open TransfiniteCompositionOfShape.FrontPrepend

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments

open CellularOriginalPrependedCutoffCells
open CellularOriginalClosedPrefixDiagram (closedOrder)
open EffectiveCellularSubcomplexExtension

universe u v w t ν

section Cofans

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i}
  {P Q P' Q' P'' Q'' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'} {f'' : P'' ⟶ Q''}

/-- Two distinct stage arrows can have exactly the same original attaching data. -/
def SameCofans (a : AttachCells.{ν} g f) (b : AttachCells.{ν} g f') : Prop :=
  a.ι = b.ι ∧ HEq a.π b.π ∧ HEq a.cofan₁ b.cofan₁ ∧ HEq a.cofan₂ b.cofan₂ ∧ HEq a.m b.m

/-- Retaining all the chosen cofan data is transitive. -/
theorem SameCofans.trans {a : AttachCells.{ν} g f} {b : AttachCells.{ν} g f'}
    {c : AttachCells.{ν} g f''} (hab : SameCofans a b) (hbc : SameCofans b c) :
    SameCofans a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.1.trans hbc.2.2.1,
   hab.2.2.2.1.trans hbc.2.2.2.1, hab.2.2.2.2.trans hbc.2.2.2.2⟩

/-- Transport of a stage arrow leaves the actual chosen cofans and their map unchanged. -/
theorem ofArrowIso_sameCofans (a : AttachCells.{ν} g f) (e : Arrow.mk f ≅ Arrow.mk f') :
    SameCofans (a.ofArrowIso e) a :=
  ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end Cofans

section CastHistory

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  (g : ∀ i, A i ⟶ B i)
  {V : Type w} [LinearOrder V] [OrderBot V] [SuccOrder V] [WellFoundedLT V]
  {P Q : C} {f f' : P ⟶ Q}

private theorem castHistory_sameCofans (h : f = f')
    (c : RelativeCellComplex.{ν} (fun _ : V => g) f) (j : V) (hj : ¬ IsMax j) :
    SameCofans ((castHistory g h c).attachCells j hj) (c.attachCells j hj) := by
  cases h
  exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end CastHistory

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
local instance : OrderTop (O (L := L) K (⊥ : WithBot J)) :=
  inferInstanceAs (OrderTop (WithTop L))

local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget
local notation "N" => history d.I K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "cut" => rawCutoff (L := L) K
local notation "Pfx" => prefixComplex d N cut
local notation "E" => OrderIso.symm (closedOrder (L := L) K)

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] in
/-- The original completed nonmaximal vertex gives a nonmaximal stage in the named prefix. -/
theorem prefixStage_notMax (j : WithTop L) (hj : ¬ IsMax j) : ¬ IsMax ((E) j) :=
  not_isMax_of_lt ((E).strictMono (lt_top_iff_ne_top.mpr (fun eq => hj (eq.symm ▸ isMax_top))))

/-- The actual chosen attachment at the transformed vertex of the named prefix. -/
abbrev prefixAttachment (j : WithTop L) (hj : ¬ IsMax j) :=
  (Pfx).attachCells ((E) j) (prefixStage_notMax K j hj)

/-- The actual old-stage prefix attachment retains both original completed cofans. -/
theorem prefixAttachment_sameCofans (j : WithTop L) (hj : ¬ IsMax j) :
    SameCofans (prefixAttachment d K raw suffix tail emptySource emptyTarget hSource hTarget j hj)
      ((D).attachCells j hj) := by
  let stage := (E) j
  let hStage := prefixStage_notMax K j hj
  let hFlat := prefixNotMax stage hStage
  let H := innerHistory d.I K raw suffix tail emptySource emptyTarget hSource hTarget
  let outer := append suffix f
  let G := fun _ : WithBot J => d.I.homFamily
  let flat := (N).attachCells stage.1 hFlat
  let step := prefixStepIso d N cut stage hStage
  have hp : SameCofans ((Pfx).attachCells stage hStage) flat := ofArrowIso_sameCofans flat step
  let innerAttachment := CellularNormalization.innerAttachment G outer H (⊥ : WithBot J) j hj
  have hf : flat = innerAttachment :=
    CellTrace.normalizedAttachment_inner G outer H emptySource emptyTarget hSource hTarget
      (⊥ : WithBot J) j hFlat hj
  have hi : SameCofans innerAttachment ((H ⊥).attachCells j hj) :=
    ofArrowIso_sameCofans _ (innerStepArrowIso G outer H (⊥ : WithBot J) j hj)
  let block := first d.I.homFamily (R (L := L)) K D suffix
  have hc : SameCofans (block.attachCells j hj) ((D).attachCells j hj) :=
    castHistory_sameCofans d.I.homFamily (append_first suffix f).symm
      (retarget d.I.homFamily (R (L := L)) D suffix.isoBot.symm) j hj
  exact hp.trans ((hf.symm ▸ hi).trans hc)

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments
