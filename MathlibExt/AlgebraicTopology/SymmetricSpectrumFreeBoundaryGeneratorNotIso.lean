/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeZeroReflectsIso
public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeBoundaryCellComplex

/-!
# The degree-zero free boundary generator is not an isomorphism

The boundary of `Δ[0]` is empty (`SSet.boundary_zero`), so the pointed boundary inclusion
`∂Δ[0]₊ ⟶ Δ[0]₊` misses the simplex `some` of the vertex of `Δ[0]` in degree zero, and is not an
isomorphism (`PointedSSet.not_isIso_addBasepoint_boundary_zero`). Since the level-zero free spectrum
functor reflects isomorphisms (`SymmetricSpectrum.isIso_of_isIso_free_zero_map`), the free boundary
generator `freeBoundaryGenerator 0 0 = F_0(∂Δ[0]₊ ⟶ Δ[0]₊)` is not an isomorphism of symmetric
spectra (`SymmetricSpectrum.LevelEvaluation.not_isIso_freeBoundaryGenerator_zero_zero`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open _root_.CategoryTheory
open scoped Simplicial

namespace MathlibExt.SpectraSource.PointedSSet

/-- The pointed boundary inclusion `∂Δ[0]₊ ⟶ Δ[0]₊` is not an isomorphism. -/
theorem not_isIso_addBasepoint_boundary_zero :
    ¬ IsIso (addBasepoint.map (SSet.boundary.{0} 0).ι) := by
  intro h
  have hright : IsIso ((Under.forget (Δ[0] : SSet.{0})).map
      (addBasepoint.map (SSet.boundary.{0} 0).ι)) :=
    Functor.map_isIso _ _
  have happ : IsIso (((Under.forget (Δ[0] : SSet.{0})).map
      (addBasepoint.map (SSet.boundary.{0} 0).ι)).app (Opposite.op ⦋0⦌)) :=
    inferInstance
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective _).1 happ).2
    (some (SSet.stdSimplex.const 0 0 (Opposite.op ⦋0⦌)))
  cases y with
  | none =>
    change (none : Option _) = some _ at hy
    exact Option.some_ne_none _ hy.symm
  | some z =>
    have hz := z.2
    simp [SSet.boundary_zero] at hz

end MathlibExt.SpectraSource.PointedSSet

namespace MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

/-- **The degree-zero free boundary generator is not an isomorphism.** -/
theorem not_isIso_freeBoundaryGenerator_zero_zero : ¬ IsIso (freeBoundaryGenerator 0 0) := by
  intro h
  have : IsIso ((SymmetricSpectrum.free 0).map
      (PointedSSet.addBasepoint.map (SSet.boundary.{0} 0).ι)) := h
  exact PointedSSet.not_isIso_addBasepoint_boundary_zero
    (SymmetricSpectrum.isIso_of_isIso_free_zero_map _)

end MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation
