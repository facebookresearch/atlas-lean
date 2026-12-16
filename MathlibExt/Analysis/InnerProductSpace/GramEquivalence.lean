/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.LinearAlgebra.Matrix.GramIsometry

/-!
# Families with equal Gram matrices are unitarily equivalent

If two finite families `v w : Fin n → V` in the same finite-dimensional complex inner product space
have the same Gram matrix (`⟪v i, v j⟫ = ⟪w i, w j⟫`), then some linear isometry equivalence of
`V` maps each `v i` to `w i`.

The map `∑ cᵢ vᵢ ↦ ∑ cᵢ wᵢ` is a well-defined isometry from the span of the `v i` onto the span of
the `w i`; it extends to all of `V` by `LinearIsometry.extend`.

## Main results

* `LinearIsometryEquiv.exists_apply_eq_of_inner_eq`
-/

@[expose] public section

open scoped InnerProductSpace
open Submodule LinearMap

namespace LinearIsometryEquiv

/-- Two finite families `v`, `w` in the same finite-dimensional complex inner product space, with
`⟪v i, v j⟫ = ⟪w i, w j⟫` for all `i`, `j`, are related by a linear isometry equivalence `U`
with `U (v i) = w i`. -/
theorem exists_apply_eq_of_inner_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (v w : Fin n → V)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ i, U (v i) = w i := by
  obtain ⟨e, he⟩ := (Matrix.gram_eq_iff_exists_linearIsometryEquiv_span v w).mp (Matrix.ext h)
  let L := (span ℂ (Set.range w)).subtypeₗᵢ.comp e.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i ↦ ?_⟩
  let x : span ℂ (Set.range v) := ⟨v i, subset_span (Set.mem_range_self i)⟩
  exact (L.extend_apply x).trans (he i)

end LinearIsometryEquiv
