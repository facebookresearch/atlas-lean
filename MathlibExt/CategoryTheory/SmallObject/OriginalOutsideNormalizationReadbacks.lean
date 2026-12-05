/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.SmallObject.NormalizedOriginalOccurrenceEquiv

/-!
# Exact inverse readbacks outside the original seed

An original outside-seed occurrence maps to its exact normalized occurrence.
Both its original outer endpoint leg and its entire inner cell map are
retained, with only the proved original generator-label cast. No assumption
is made on cofibrancy or monicity of a restricted coefficient comparison.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
universe w w' ν t u v
open CategoryTheory Limits HomotopicalAlgebra
namespace CategoryTheory.SmallObject.OriginalOutsideNormalizationReadbacks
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
abbrev used := Σ j, (inner j).Cells
abbrev E := NormalizedOriginalOccurrenceEquiv.occurrenceEquiv g outer inner
  emptySource emptyTarget hSource hTarget

def endpoint (a : used (g := g) (outer := outer) (inner := inner)) : B a.2.i ⟶ Y :=
  a.2.ι ≫ outer.incl.app (Order.succ a.1)

private theorem endpoint_transport
    (a b : used (g := g) (outer := outer) (inner := inner)) (h : a = b) :
    eqToHom (congrArg (fun a : used (g := g) (outer := outer) (inner := inner) => B a.2.i) h) ≫
      endpoint g outer inner b = endpoint g outer inner a := by
  cases h
  exact Category.id_comp _

/-- The inverse occurrence equivalence retains the whole original generator label. -/
theorem inverse_label (a : used (g := g) (outer := outer) (inner := inner)) :
    ((E g outer inner emptySource emptyTarget hSource hTarget).symm a).i = a.2.i :=
  (NormalizedOriginalOccurrenceEquiv.label g outer inner
    emptySource emptyTarget hSource hTarget _).trans
    (congrArg (fun a : used (g := g) (outer := outer) (inner := inner) => a.2.i)
      ((E g outer inner emptySource emptyTarget hSource hTarget).apply_symm_apply a))

/-- The inverse occurrence equivalence retains both original inner and outer endpoint maps. -/
theorem inverse_cell (a : used (g := g) (outer := outer) (inner := inner)) :
    ((E g outer inner emptySource emptyTarget hSource hTarget).symm a).ι =
      eqToHom (congrArg B (inverse_label g outer inner emptySource emptyTarget hSource hTarget a)) ≫
        a.2.ι ≫ outer.incl.app (Order.succ a.1) := by
  let b := (E g outer inner emptySource emptyTarget hSource hTarget).symm a
  let r := E g outer inner emptySource emptyTarget hSource hTarget b
  have h : r = a := (E g outer inner emptySource emptyTarget hSource hTarget).apply_symm_apply a
  have he := endpoint_transport g outer inner r a h
  have hc :
      eqToHom (congrArg B (NormalizedOriginalOccurrenceEquiv.label g outer inner
        emptySource emptyTarget hSource hTarget b)) ≫
        eqToHom (congrArg (fun a : used (g := g) (outer := outer) (inner := inner) => B a.2.i) h) =
      eqToHom (congrArg B (inverse_label g outer inner
        emptySource emptyTarget hSource hTarget a)) := by
    exact eqToHom_trans _ _
  calc
    _ = eqToHom (congrArg B (NormalizedOriginalOccurrenceEquiv.label g outer inner
        emptySource emptyTarget hSource hTarget b)) ≫ endpoint g outer inner r :=
      NormalizedOriginalOccurrenceEquiv.cell g outer inner emptySource emptyTarget hSource hTarget b
    _ = eqToHom (congrArg B (NormalizedOriginalOccurrenceEquiv.label g outer inner
        emptySource emptyTarget hSource hTarget b)) ≫
          (eqToHom (congrArg
            (fun a : used (g := g) (outer := outer) (inner := inner) => B a.2.i) h) ≫
              endpoint g outer inner a) :=
      congrArg (fun a => eqToHom (congrArg B (NormalizedOriginalOccurrenceEquiv.label g outer inner
        emptySource emptyTarget hSource hTarget b)) ≫ a) he.symm
    _ = _ := by
      rw [← Category.assoc, hc]
      rfl

end CategoryTheory.SmallObject.OriginalOutsideNormalizationReadbacks
