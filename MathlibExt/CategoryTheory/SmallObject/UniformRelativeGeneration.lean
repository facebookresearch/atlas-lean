/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
-- Source: https://github.com/facebookresearch/atlas-lean/blob/cf9dc0e690eabebfa763b01cf3492e08ef822c88/MathlibExt/AlgebraicTopology/ModelCategory/CofibrantlyGenerated/RelativeSmallness.lean
module

public import MathlibExt.CategoryTheory.SmallObject.RelativeSourceSmallness
public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# A common small-object cardinal from uniform relative source smallness

For two small generating families, one regular cardinal bounds all their generator source
bounds. In a locally small category with the required colimits and ordinal iterations, both
families satisfy the small object argument at that cardinal.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe w u v
open CategoryTheory Limits MorphismProperty Cardinal
open CategoryTheory.SmallObject

namespace CategoryTheory.SmallObject

variable {C : Type u} [Category.{v} C]

/-- If two small morphism properties have uniform relative source smallness, a single
regular cardinal lies strictly above every generator source bound of both properties. -/
theorem exists_common_relative_source_bound
    (I J : MorphismProperty C) [I.IsSmall.{w}] [J.IsSmall.{w}]
    (hI : UniformRelativeSourceSmallness.{w} I)
    (hJ : UniformRelativeSourceSmallness.{w} J) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧
      (∀ i : I.toSet, UniformRelativeSourceSmallness.sourceBound hI i < κ) ∧
      (∀ j : J.toSet, UniformRelativeSourceSmallness.sourceBound hJ j < κ) := by
  let K := I.toSet ⊕ J.toSet
  let β : K → Cardinal.{w} := fun s =>
    match s with
    | .inl i => UniformRelativeSourceSmallness.sourceBound hI i
    | .inr j => UniformRelativeSourceSmallness.sourceBound hJ j
  let ranks : K → Type w := fun s => (β s).ord.ToType
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w} ranks
  have hb (s : K) : β s < κ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, ranks, Cardinal.mk_ord_toType] using h s
  exact ⟨κ, hκ, fun i => hb (.inl i), fun j => hb (.inr j)⟩

/-- A small morphism property with uniform relative source smallness satisfies
`I.IsCardinalForSmallObjectArgument κ` when the regular cardinal `κ` exceeds all its
source bounds. The category must be locally small and have pushouts, coproducts of the
working size, and iterations of shape `κ.ord.ToType`, which has a bottom element. -/
theorem isCardinalForSmallObjectArgument_of_uniform_bounds
    (I : MorphismProperty C) [I.IsSmall.{w}] [LocallySmall.{w} C]
    [HasPushouts C] [HasCoproducts.{w} C]
    (hI : UniformRelativeSourceSmallness.{w} I)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [HasIterationOfShape κ.ord.ToType C]
    (hκ : ∀ i : I.toSet, UniformRelativeSourceSmallness.sourceBound hI i < κ) :
    I.IsCardinalForSmallObjectArgument κ where
  isSmall := inferInstance
  locallySmall := inferInstance
  hasPushouts := inferInstance
  hasCoproducts := inferInstance
  hasIterationOfShape := inferInstance
  preservesColimit i hi f c :=
    UniformRelativeSourceSmallness.preservesColimit_relativeCellComplex hI κ i hi
      (hκ ⟨Arrow.mk i, hi⟩) f c

/-- Two small morphism properties with uniform relative source smallness satisfy
`IsCardinalForSmallObjectArgument` at one regular cardinal. The category must be locally
small, have pushouts and coproducts of the working size, and admit iterations of shape
`κ.ord.ToType` for every regular `κ` (`hIteration`). The ordinal type of the returned
cardinal comes with a bottom element. -/
theorem exists_common_relative_generation_cardinal
    (I J : MorphismProperty C) [I.IsSmall.{w}] [J.IsSmall.{w}]
    [LocallySmall.{w} C] [HasPushouts C] [HasCoproducts.{w} C]
    (hI : UniformRelativeSourceSmallness.{w} I)
    (hJ : UniformRelativeSourceSmallness.{w} J)
    (hIteration : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], HasIterationOfShape κ.ord.ToType C) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : OrderBot κ.ord.ToType),
      I.IsCardinalForSmallObjectArgument κ ∧ J.IsCardinalForSmallObjectArgument κ := by
  obtain ⟨κ, hκ, hIκ, hJκ⟩ := exists_common_relative_source_bound I J hI hJ
  let _ : Fact κ.IsRegular := ⟨hκ⟩
  let _ : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκ.ne_zero
  let bottom : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot κ.ord.ToType
  let _ : OrderBot κ.ord.ToType := bottom
  let _ : HasIterationOfShape κ.ord.ToType C := hIteration κ
  exact ⟨κ, inferInstance, bottom,
    isCardinalForSmallObjectArgument_of_uniform_bounds I hI κ hIκ,
    isCardinalForSmallObjectArgument_of_uniform_bounds J hJ κ hJκ⟩

end CategoryTheory.SmallObject
