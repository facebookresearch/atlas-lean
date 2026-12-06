/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeZeroRetraction
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# The level-zero free spectrum functor reflects isomorphisms

For a map `f : K ⟶ L` of pointed simplicial sets, the level-zero generators `freeι 0` and their
natural retractions `freeιZeroRetraction` exhibit `f` as a retract, in the arrow category, of the
level-zero map `(free 0).map f` evaluated at level `0` (`SymmetricSpectrum.retractArrowFreeZero`).
Since isomorphisms are stable under retracts
(`MorphismProperty.IsStableUnderRetracts.isomorphisms`), `f` is an isomorphism whenever
`(free 0).map f` is (`SymmetricSpectrum.isIso_of_isIso_free_zero_map`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource.SymmetricSpectrum

open _root_.CategoryTheory

/-- `f` is a retract of the level-zero image of `(free 0).map f`, through the two natural split
unit legs `freeι 0` and `freeιZeroRetraction`. -/
def retractArrowFreeZero {K L : PointedSSet.{0}} (f : K ⟶ L) :
    RetractArrow f ((evaluation 0).map ((free 0).map f)) where
  i := Arrow.homMk (freeι 0 K) (freeι 0 L) (freeι_naturality f).symm
  r := Arrow.homMk (freeιZeroRetraction K) (freeιZeroRetraction L)
    (freeιZeroRetraction_naturality f).symm
  retract := Arrow.hom_ext _ _ (freeι_zero_retraction K) (freeι_zero_retraction L)

/-- The level-zero free spectrum functor reflects isomorphisms. -/
theorem isIso_of_isIso_free_zero_map {K L : PointedSSet.{0}} (f : K ⟶ L)
    [IsIso ((free 0).map f)] : IsIso f :=
  (MorphismProperty.isomorphisms _).of_retract (retractArrowFreeZero f)
    (Functor.map_isIso (evaluation 0) ((free 0).map f))

end MathlibExt.SpectraSource.SymmetricSpectrum
