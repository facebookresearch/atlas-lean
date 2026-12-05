/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.RawCellularSubcomplexInclusion

open CategoryTheory Limits SmallObject HomotopicalAlgebra
open RawCellularSubcomplexInclusion

universe u v w

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (seed : CellularSubcomplex c) (heff : EffectiveCofibrations C)

example (j : O) (hj : ¬ IsMax j) :
    let H := inclusionFront d c seed heff
    let F := RawCellularSubcomplexFrontComplex.front d c seed heff (𝟙 seed.endpoint)
    H.F = F.F ∧ H.attachCells j hj = F.attachCells j hj ∧
      H.isoBot.inv ≫ H.incl.app ⊥ = seed.inclusion := by
  exact ⟨rfl, rfl, (inclusionFront d c seed heff).fac⟩

example (a : (inclusionFront d c seed heff).Cells) :
    let e := complementEquiv d c seed heff
    let b := (e a).1
    a.j = b.j ∧ a.i = b.i ∧ e.symm (e a) = a ∧
      a.ι = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (RawCellularSubcomplexFrontComplex.rawLabel d c seed heff (𝟙 seed.endpoint)
          (occurrenceEquiv d c seed heff a))) ≫ b.ι := by
  exact ⟨rfl, RawCellularSubcomplexFrontComplex.rawLabel d c seed heff (𝟙 seed.endpoint)
    (occurrenceEquiv d c seed heff a), (complementEquiv d c seed heff).symm_apply_apply a,
    complement_cell d c seed heff a⟩

example :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    (arrowIso d c seed).hom.left = 𝟙 seed.endpoint ∧
      (arrowIso d c seed).inv.right = pushout.inl seed.inclusion (𝟙 seed.endpoint) :=
  ⟨rfl, endpointIso_inv d c seed⟩
