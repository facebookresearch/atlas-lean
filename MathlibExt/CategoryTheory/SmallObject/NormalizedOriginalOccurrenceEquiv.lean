/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.CellTrace

/-!
# All original occurrences in a flattened relative cell history

The exact normalized attachment equality identifies each flattened occurrence
with one whole original inner occurrence. The inverse uses the same original
outer index, inner stage and occurrence, transporting only the attachment
index. Empty greatest-inner joins produce no occurrence. Outside-seed
restriction preserves the same whole labels and endpoint composites.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
universe w w' ν t u v
open CategoryTheory Limits HomotopicalAlgebra
namespace CategoryTheory.SmallObject.NormalizedOriginalOccurrenceEquiv
open CellularNormalization

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {K : J → Type w'} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
  [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)]
  {I : Type t} {A B : I → C} (g : ∀ i, A i ⟶ B i)
  {X Y : C} {f : X ⟶ Y} (outer : TransfiniteCompositionOfShape J f)
  (inner : ∀ j, RelativeCellComplex.{ν} (fun _ : K j => g)
    (outer.F.map (homOfLE (Order.le_succ j))))
  (emptySource : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local instance : WellFoundedLT (Index K) := lexWellFounded
local instance : SuccOrder (Index K) := flatSuccOrder

abbrev normalized := CellTrace.normalizedComplex (fun _ : J => g) outer inner
  emptySource emptyTarget hSource hTarget
abbrev used := Σ j, (inner j).Cells

private theorem cast_inverse {α β : Type ν} (h : α = β) (a : α) :
    cast h.symm (cast h a) = a := by
  cases h
  rfl

private theorem cast_inverse' {α β : Type ν} (h : α = β) (a : β) :
    cast h (cast h.symm a) = a := by
  cases h
  rfl

def fromOriginal (a : used (g := g) (outer := outer) (inner := inner)) :
    (normalized g outer inner emptySource emptyTarget hSource hTarget).Cells := by
  let j := a.1
  let k := a.2.j
  let hk := a.2.hj
  let ha : ¬ IsMax (vertex j k) := not_isMax_of_lt
    (Sigma.Lex.right _ _ (Order.lt_succ_iff_not_isMax.mpr hk))
  let h := CellTrace.normalizedAttachment_inner (fun _ : J => g) outer inner
    emptySource emptyTarget hSource hTarget j k ha hk
  exact { j := vertex j k, hj := ha, k := cast (congrArg (fun b => b.ι) h).symm a.2.k }

/-- Flattened occurrences are exactly all whole original inner occurrences. -/
def occurrenceEquiv : (normalized g outer inner emptySource emptyTarget hSource hTarget).Cells ≃
    used (g := g) (outer := outer) (inner := inner) where
  toFun := CellTrace.originalCell (fun _ : J => g) outer inner
    emptySource emptyTarget hSource hTarget
  invFun := fromOriginal g outer inner emptySource emptyTarget hSource hTarget
  left_inv a := by
    rcases a with ⟨⟨j, k⟩, ha, z⟩
    let hk := CellTrace.normalizedCell_inner_notMax (fun _ : J => g) outer inner
      emptySource emptyTarget hSource hTarget ({ j := vertex j k, hj := ha, k := z })
    let h := CellTrace.normalizedAttachment_inner (fun _ : J => g) outer inner
      emptySource emptyTarget hSource hTarget j k ha hk
    let hι := congrArg AttachCells.ι h
    change ({ j := vertex j k, hj := ha, k := cast hι.symm (cast hι z) } :
      (normalized g outer inner emptySource emptyTarget hSource hTarget).Cells) = _
    exact congrArg
      (fun z => ({ j := vertex j k, hj := ha, k := z } :
        (normalized g outer inner emptySource emptyTarget hSource hTarget).Cells))
      (cast_inverse hι z)
  right_inv a := by
    rcases a with ⟨j, ⟨k, hk, z⟩⟩
    let ha : ¬ IsMax (vertex j k) := not_isMax_of_lt
      (Sigma.Lex.right _ _ (Order.lt_succ_iff_not_isMax.mpr hk))
    let h := CellTrace.normalizedAttachment_inner (fun _ : J => g) outer inner
      emptySource emptyTarget hSource hTarget j k ha hk
    let hι := congrArg AttachCells.ι h
    change (⟨j, ⟨k, hk, cast hι (cast hι.symm z)⟩⟩ :
      used (g := g) (outer := outer) (inner := inner)) = _
    exact congrArg
      (fun z => (⟨j, ⟨k, hk, z⟩⟩ : used (g := g) (outer := outer) (inner := inner)))
      (cast_inverse' hι z)

/-- The exact original generating label is retained under flattening. -/
theorem label (a : (normalized g outer inner emptySource emptyTarget hSource hTarget).Cells) :
    a.i = (occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget a).2.i :=
  (CellTrace.originalCell_label (fun _ : J => g) outer inner
    emptySource emptyTarget hSource hTarget a).symm

/-- The whole original inner codomain map retains its exact original outer endpoint leg. -/
theorem cell (a : (normalized g outer inner emptySource emptyTarget hSource hTarget).Cells) :
    a.ι = eqToHom (congrArg B (label g outer inner emptySource emptyTarget hSource hTarget a)) ≫
      (occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget a).2.ι ≫
        outer.incl.app (Order.succ
          (occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget a).1) :=
  CellTrace.originalCell_endpoint (fun _ : J => g) outer inner
    emptySource emptyTarget hSource hTarget a

/-- Outside-seed restriction retains exactly the same whole original normalized occurrences. -/
def outsideEquiv (seed : Set (used (g := g) (outer := outer) (inner := inner))) :
    {a : (normalized g outer inner emptySource emptyTarget hSource hTarget).Cells //
      occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget a ∉ seed} ≃
        {a : used (g := g) (outer := outer) (inner := inner) // a ∉ seed} where
  toFun a := ⟨occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget a.1, a.2⟩
  invFun a := ⟨(occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget).symm a.1, by
    rw [(occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget).apply_symm_apply]
    exact a.2⟩
  left_inv a := Subtype.ext
    ((occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget).symm_apply_apply a.1)
  right_inv a := Subtype.ext
    ((occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget).apply_symm_apply a.1)

end CategoryTheory.SmallObject.NormalizedOriginalOccurrenceEquiv
