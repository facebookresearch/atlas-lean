/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.ModelCategory.OriginalCompactSourceEligibility

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite
open HomotopicalAlgebra HomotopicalAlgebra.CellularLocalizationSmallness

universe w u v

noncomputable section

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ} (h : CellularSource d)
  (K : MorphismProperty C) [K.IsSmall.{w}] (hK : K ≤ cofibrations C)
  (γ : K.toSet → Cardinal.{w})
  (hcompact : ∀ a : K.toSet, IsCellularCompactAt.{w} d.I a.1.left (γ a))
  (μ : Cardinal.{w}) [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  (hμ : ∀ a : K.toSet, γ a < μ)

example {X Y : C} (f : X ⟶ Y)
    (H : RelativeCellComplex.{w} (fun _ : μ.ord.ToType => K.homFamily) f)
    (s : Cocone H.F) (hs : IsColimit s) (a : K.toSet) :
    IsColimit ((coyoneda.obj (op a.1.left)).mapCocone s) := by
  let _ : K.IsCardinalForSmallObjectArgument μ :=
    eligibleAt_of_compactSources h K hK γ hcompact μ hμ
  let _ : PreservesColimit H.F (coyoneda.obj (op a.1.left)) :=
    SmallObject.preservesColimit K μ a.1.hom a.2 f H
  exact isColimitOfPreserves (coyoneda.obj (op a.1.left)) hs

example (f g : Arrow C) (σ : f ⟶ g) :
    let _ : K.IsCardinalForSmallObjectArgument μ :=
      eligibleAt_of_compactSources h K hK γ hcompact μ hμ
    let D := SmallObject.functorialFactorizationData K μ
    D.Z.map σ = SmallObject.objMap K μ σ ∧
      D.i.app f = SmallObject.ιObj K μ f.hom ∧
      D.p.app f = SmallObject.πObj K μ f.hom ∧
      (SmallObject.relativeCellComplexιObj K μ f.hom).isoBot.inv ≫
        (SmallObject.relativeCellComplexιObj K μ f.hom).incl.app ⊥ = D.i.app f ∧
      D.i.app f ≫ D.p.app f = f.hom := by
  let _ : K.IsCardinalForSmallObjectArgument μ :=
    eligibleAt_of_compactSources h K hK γ hcompact μ hμ
  exact ⟨rfl, rfl, rfl, (SmallObject.relativeCellComplexιObj K μ f.hom).fac,
    (SmallObject.functorialFactorizationData K μ).fac_app (f := f)⟩
