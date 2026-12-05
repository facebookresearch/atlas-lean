/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontLater

open CategoryTheory Limits HomotopicalAlgebra
open EffectiveCellularSubcomplexContainment RawCellularSubcomplexFrontComplex
open CellularNestedRawFrontLater

universe u v w

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

example (j : O) (hj : ¬ IsMax j) :
    let H := laterFront d hCell c s t hst k
    let G := front d c t hCell.effectiveCofibrations (laterCompletion d hCell c s t hst k)
    H.attachCells j hj = G.attachCells j hj ∧
      H.isoBot.inv ≫ H.incl.app ⊥ =
        CellularNestedRawFrontComparison.comparison d hCell c s t hst k :=
  ⟨rfl, (laterFront d hCell c s t hst k).fac⟩

example (z : {a : c.Cells // a ∉ t.support}) :
    let E := complementEquiv d hCell c s t hst k
    E (E.symm z) = z ∧ (E.symm z).j = z.1.j := by
  refine ⟨(complementEquiv d hCell c s t hst k).apply_symm_apply z, rfl⟩

example (cell : (laterFront d hCell c s t hst k).Cells) :
    let original := occurrenceEquiv d hCell c s t hst k cell
    let raw := (complementEquiv d hCell c s t hst k cell).1
    cell.ι = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
      (rawLabel d c t hCell.effectiveCofibrations (laterCompletion d hCell c s t hst k)
        original)) ≫ raw.ι ≫ pushout.inl s.inclusion k :=
  complement_cell d hCell c s t hst k cell

example :
    let H := laterFront d hCell c s t hst k
    pushout.inr (CellularNestedRawFrontComparison.a d hCell c s t hst) k ≫
      (H.isoBot.inv ≫ H.incl.app ⊥) = pushout.inr s.inclusion k :=
  completion_fac d hCell c s t hst k
