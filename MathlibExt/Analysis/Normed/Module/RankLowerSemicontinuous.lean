/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of the rank of continuous linear maps

For continuous linear maps `E →L[𝕜] F` into a finite-dimensional normed space over a complete
field, the rank (the dimension of the range) can only jump up under small perturbations: for every
natural number `r`, the maps of rank at least `r` form an open set. Mathlib proves this in terms of
the cardinal-valued rank (`isOpen_setOfPred_nat_le_rank`); this file restates it with the
dimension of the range as a natural number, as a lower semicontinuity statement, and, taking
`r = dim F`, as the openness of the set of surjective continuous linear maps, the companion of
Mathlib's `ContinuousLinearMap.isOpen_injective`.

## Main results

* `ContinuousLinearMap.isOpen_setOf_le_finrank_range`: the maps of rank at least `r` form an open
  set.
* `ContinuousLinearMap.lowerSemicontinuous_finrank_range`: the rank is a lower semicontinuous
  function of the map.
* `ContinuousLinearMap.isOpen_surjective`: the surjective maps form an open set.
* `ContinuousLinearMap.surjective_iff_finrank_range_eq`,
  `ContinuousLinearMap.injective_iff_finrank_range_eq`: surjectivity and injectivity in terms of
  the rank.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., proof of Proposition 4.1, which uses
  the openness of the full-rank conditions on linear maps.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Surjectivity in terms of the rank.** A continuous linear map into a finite-dimensional
space is surjective if and only if the dimension of its range equals the dimension of the
target. -/
theorem surjective_iff_finrank_range_eq [FiniteDimensional 𝕜 F] (L : E →L[𝕜] F) :
    Function.Surjective L ↔
      Module.finrank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F)) = Module.finrank 𝕜 F := by
  change Function.Surjective (L : E →ₗ[𝕜] F) ↔ _
  rw [← LinearMap.range_eq_top]
  exact ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

/-- **Injectivity in terms of the rank.** A continuous linear map out of a finite-dimensional
space is injective if and only if the dimension of its range equals the dimension of the
source. -/
theorem injective_iff_finrank_range_eq [FiniteDimensional 𝕜 E] (L : E →L[𝕜] F) :
    Function.Injective L ↔
      Module.finrank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F)) = Module.finrank 𝕜 E := by
  refine ⟨fun h ↦ LinearMap.finrank_range_of_inj h, fun h ↦ ?_⟩
  have hker := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[𝕜] F)
  change Function.Injective (L : E →ₗ[𝕜] F)
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- **The rank of a continuous linear map is lower semicontinuous, open-set form.** Let `𝕜` be a
complete nontrivially normed field, `E` a normed space and `F` a finite-dimensional normed space
over `𝕜`. For every natural number `r`, the set of continuous linear maps `E →L[𝕜] F` whose range
has dimension at least `r` is open. This is Mathlib's `isOpen_setOfPred_nat_le_rank`, stated with
the dimension of the range as a natural number. -/
theorem isOpen_setOf_le_finrank_range [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] (r : ℕ) :
    IsOpen {L : E →L[𝕜] F | r ≤ Module.finrank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F))} := by
  convert isOpen_setOfPred_nat_le_rank (𝕜 := 𝕜) (E := E) (F := F) r using 3 with L
  rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]

/-- **The rank of a continuous linear map is lower semicontinuous.** Let `𝕜` be a complete
nontrivially normed field, `E` a normed space and `F` a finite-dimensional normed space over `𝕜`.
The function sending a continuous linear map `E →L[𝕜] F` to the dimension of its range is lower
semicontinuous: maps close enough to `L` have rank at least the rank of `L`. -/
theorem lowerSemicontinuous_finrank_range [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] :
    LowerSemicontinuous fun L : E →L[𝕜] F ↦ Module.finrank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F)) :=
  fun _ r hr ↦ (isOpen_setOf_le_finrank_range (r + 1)).mem_nhds (Nat.succ_le_of_lt hr)

/-- **Surjective continuous linear maps form an open set.** Let `𝕜` be a complete nontrivially
normed field, `E` a normed space and `F` a finite-dimensional normed space over `𝕜`. The set of
surjective continuous linear maps `E →L[𝕜] F` is open. -/
theorem isOpen_surjective [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] :
    IsOpen {L : E →L[𝕜] F | Function.Surjective L} := by
  have h : {L : E →L[𝕜] F | Function.Surjective L} =
      {L : E →L[𝕜] F | Module.finrank 𝕜 F ≤ Module.finrank 𝕜 (LinearMap.range (L : E →ₗ[𝕜] F))} :=
    Set.ext fun L ↦ (surjective_iff_finrank_range_eq L).trans
      ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (Submodule.finrank_le _) h⟩
  rw [h]
  exact isOpen_setOf_le_finrank_range _

end ContinuousLinearMap
