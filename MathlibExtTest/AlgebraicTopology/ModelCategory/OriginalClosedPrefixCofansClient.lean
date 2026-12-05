/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalClosedPrefixCofanReadback

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open CellularOriginalPrependedCutoffCells CellularOriginalClosedPrefixDiagram

universe w v u

noncomputable section
set_option autoImplicit false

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

open CellularOriginalClosedPrefixAttachments
open EffectiveCellularSubcomplexExtension (prefixComplex)
open TransfiniteCompositionOfShape.OriginalWithTop (old_notMax attachment_max_index)

local instance : OrderTop (O (L := L) K (⊥ : WithBot J)) :=
  inferInstanceAs (OrderTop (WithTop L))
local instance : SuccOrder (Index (blocks (R (L := L)) K)) := flatSuccOrder
local instance : WellFoundedLT (Index (blocks (R (L := L)) K)) := lexWellFounded

local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget

variable (j : WithTop L) (hj : ¬ IsMax j)

local notation "Patt" => prefixAttachment d K raw suffix tail
  emptySource emptyTarget hSource hTarget j hj
local notation "Datt" => RelativeCellComplex.attachCells D j hj
local notation "hC" => prefixAttachment_sameCofans d K raw suffix tail
  emptySource emptyTarget hSource hTarget j hj
local notation "decode" => SameCofans.indexEquiv hC

/-- The actual chosen prefix cofans retain both injections at the same decoded index. -/
public theorem original_closed_prefix_cofan_injections (index : (Patt).ι) :
    HEq ((Patt).cofan₁.inj index) ((Datt).cofan₁.inj ((decode) index)) ∧
      HEq ((Patt).cofan₂.inj index) ((Datt).cofan₂.inj ((decode) index)) :=
  ⟨(hC).sourceInjection index, (hC).targetInjection index⟩

example (index : (Patt).ι) : (Patt).π index = (Datt).π ((decode) index) :=
  (hC).label_eq index

example (i : L) (h : IsMax i) :
    (prefixAttachment d K raw suffix tail emptySource emptyTarget hSource hTarget
      (i : WithTop L) (old_notMax i)).ι = PEmpty.{w + 1} :=
  (prefixAttachment_sameCofans d K raw suffix tail emptySource emptyTarget hSource hTarget
      (i : WithTop L) (old_notMax i)).1.trans
    (attachment_max_index d.I.homFamily raw emptySource emptyTarget hSource hTarget i h)
