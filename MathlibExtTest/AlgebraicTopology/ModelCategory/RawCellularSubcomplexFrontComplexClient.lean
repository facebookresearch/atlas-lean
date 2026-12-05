/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.RawCellularSubcomplexFrontComplex

/-! # The raw front reads back the literal ambient occurrences, labels and cells -/

set_option autoImplicit false
noncomputable section

universe u v w

open CategoryTheory Limits SmallObject HomotopicalAlgebra
open RawCellularSubcomplexFrontComplex

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (seed : CellularSubcomplex c) (heff : EffectiveCofibrations C)
  {D : C} (completion : seed.endpoint ⟶ D)

/-- A front occurrence is a raw ambient occurrence with the same label and raw cell map. -/
example (a : (front d c seed heff completion).Cells) :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    a.j = (rawEmbedding d c seed heff completion a).j ∧
      a.i = (rawEmbedding d c seed heff completion a).i ∧
      a.ι = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawLabel d c seed heff completion a)) ≫
          (rawEmbedding d c seed heff completion a).ι ≫
            pushout.inl seed.inclusion completion :=
  ⟨rfl, rawLabel d c seed heff completion a, rawCell d c seed heff completion a⟩

/-- Every raw occurrence outside the seed returns as itself, with its label and cell. -/
example (a : {a : c.Cells // a ∉ seed.support}) :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    rawEmbedding d c seed heff completion (rawToFront d c seed heff completion a) = a.1 ∧
      (rawToFront d c seed heff completion a).i = a.1.i ∧
      (rawToFront d c seed heff completion a).ι =
        eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
          (rawToFront_label d c seed heff completion a)) ≫ a.1.ι ≫
            pushout.inl seed.inclusion completion :=
  ⟨rawToFront_image d c seed heff completion a, rawToFront_label d c seed heff completion a,
    rawToFront_cell d c seed heff completion a⟩

/-- The front record has the actual diagram, bottom leg and whole endpoint colimit. -/
example :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    let F := front d c seed heff completion
    F.F = RawCellularSubcomplexFrontStages.completed d c seed completion ∧
      F.isoBot.inv ≫ F.incl.app ⊥ = pushout.inr seed.inclusion completion ∧
      Nonempty (IsColimit (Cocone.mk (pushout seed.inclusion completion) F.incl)) := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let F := front d c seed heff completion
  exact ⟨rfl, F.fac, ⟨F.isColimit⟩⟩

/-- Both directions of the full equivalence use the existing native embeddings. -/
example (a : (front d c seed heff completion).Cells)
    (b : {a : c.Cells // a ∉ seed.support}) :
    let e := rawComplementEquiv d c seed heff completion
    (e a).1 = rawEmbedding d c seed heff completion a ∧
      e.symm b = rawToFront d c seed heff completion b ∧ e.symm (e a) = a ∧ e (e.symm b) = b := by
  let e := rawComplementEquiv d c seed heff completion
  exact ⟨rfl, rfl, e.symm_apply_apply a, e.apply_symm_apply b⟩
