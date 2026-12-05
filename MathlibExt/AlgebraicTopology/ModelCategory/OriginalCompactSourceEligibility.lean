/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularLocalizationSmallness

/-!
# Fixed-rank small-object eligibility from original cellular compactness

A supplied family of original cofibrations admits the small-object argument at
any specified regular working rank strictly above its actual source bounds. The
original cellular source still uses its own fixed-rank factory. This does not
assert acyclicity of the supplied family for a localized weak class.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite

namespace HomotopicalAlgebra.CellularLocalizationSmallness

universe w u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ}

/-- The given working rank is eligible using the original compactness bounds of the actual
sources. Only the rank in this eligibility record changes; the original I-factory is unchanged. -/
theorem eligibleAt_of_compactSources (h : CellularSource d)
    (K : MorphismProperty C) [K.IsSmall.{w}] (hK : K ≤ cofibrations C)
    (γ : K.toSet → Cardinal.{w})
    (hcompact : ∀ a : K.toSet, IsCellularCompactAt.{w} d.I a.1.left (γ a))
    (μ : Cardinal.{w}) [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
    (hμ : ∀ a : K.toSet, γ a < μ) : K.IsCardinalForSmallObjectArgument μ where
  locallySmall := by
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    exact SmallObject.locallySmall d.I κ
  hasCoproducts := d.hasCoproducts
  hasIterationOfShape := d.hasIterationOfShape (T := μ.ord.ToType)
  preservesColimit i hi _ c := by
    let a : K.toSet := ⟨Arrow.mk i, hi⟩
    let _ : c.F.IsWellOrderContinuous := c.toTransfiniteCompositionOfShape.isWellOrderContinuous
    let _ : (cofibrations C).IsStableUnderCoproducts.{w} := by
      rw [← trivialFibrations_llp]
      infer_instance
    have hSteps : (K.coproducts.{w}).pushouts ≤ cofibrations C :=
      (pushouts_monotone (coproducts_le_iff.mpr hK)).trans (cofibrations C).pushouts_le
    exact preserves_original_cofibration_chain_of_compact h (hcompact a) μ (hμ a) c.F
      (fun j hj => hSteps _ ((c.transfiniteCompositionOfShape' (I := K)
        (fun cell => cell.i.2)).map_mem j hj))

end HomotopicalAlgebra.CellularLocalizationSmallness
