/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Compactness of orthogonal and unitary groups

We prove that the unitary group `Matrix.unitaryGroup n 𝕜` of `n × n` matrices over `𝕜 = ℝ` or
`ℂ` (any `RCLike` field) and its special subgroup `Matrix.specialUnitaryGroup n 𝕜` are compact
subsets of `Matrix n n 𝕜`; in particular the orthogonal group `Matrix.orthogonalGroup n ℝ` and
the special orthogonal group `Matrix.specialOrthogonalGroup n ℝ` are compact. The argument is
"closed and bounded": the unitary group is the closed set `{U | Uᴴ U = 1 ∧ U Uᴴ = 1}`, and the
entries of a unitary matrix have norm at most `1` (Mathlib's `entry_norm_bound_of_unitary`), so
it lies in a product of closed unit balls. The special unitary group is the closed subset cut out
by `det U = 1`.

We also prove that the unitary elements of a C⋆-ring that is a proper metric space (for instance a
finite-dimensional C⋆-algebra over `ℝ` or `ℂ`) form a compact set, which covers the unitary
operators `unitary (E →L[𝕜] E)` of a finite-dimensional inner product space `E`.

## Main declarations

* `Matrix.isCompact_unitaryGroup`, `Matrix.isCompact_specialUnitaryGroup`,
  `Matrix.isCompact_orthogonalGroup`, `Matrix.isCompact_specialOrthogonalGroup`, and the
  corresponding `CompactSpace` instances on the subtypes.
* `isCompact_unitary`: the unitary elements of a proper C⋆-ring form a compact set, with the
  `CompactSpace` instance on `unitary A`.
* `ContinuousLinearMap.isCompact_unitary`: the unitary operators of a finite-dimensional inner
  product space form a compact set.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Examples 7.27 and 7.28 (the compactness of `O(n)` and `SO(n)`).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Metric

/-! ### Unitary elements of a proper C⋆-ring -/

section CStarRing

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- In a C⋆-ring, every unitary element has norm at most `1`. -/
private theorem norm_le_one_of_mem_unitary {U : A} (hU : U ∈ unitary A) : ‖U‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim U 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

/-- In a C⋆-ring `A` that is a proper metric space (for instance a finite-dimensional C⋆-algebra
over `ℝ` or `ℂ`), the set of unitary elements is compact. -/
theorem isCompact_unitary [ProperSpace A] : IsCompact (unitary A : Set A) :=
  (isCompact_closedBall (0 : A) 1).of_isClosed_subset isClosed_unitary fun _ hU =>
    mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_unitary hU)

/-- In a C⋆-ring `A` that is a proper metric space, the unitary group `unitary A` is a compact
space. -/
instance [ProperSpace A] : CompactSpace (unitary A) :=
  isCompact_iff_compactSpace.mp isCompact_unitary

end CStarRing

/-- The unitary operators of a finite-dimensional inner product space `E` over `𝕜 = ℝ` or `ℂ`
(the continuous linear maps `U : E →L[𝕜] E` with `U† U = U U† = 1`) form a compact subset of
`E →L[𝕜] E`. The completeness assumption on `E`, which the adjoint (the star operation on
`E →L[𝕜] E`) requires, holds for every finite-dimensional `E`. -/
theorem ContinuousLinearMap.isCompact_unitary {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] :
    IsCompact (unitary (E →L[𝕜] E) : Set (E →L[𝕜] E)) := by
  have : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper 𝕜 _
  exact _root_.isCompact_unitary

/-! ### Matrix groups -/

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n] (𝕜 : Type*) [RCLike 𝕜]

/-- The unitary group `Matrix.unitaryGroup n 𝕜` is a closed subset of `Matrix n n 𝕜`, for
`𝕜 = ℝ` or `ℂ`. -/
theorem isClosed_unitaryGroup : IsClosed (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  isClosed_unitary

/-- The special unitary group `Matrix.specialUnitaryGroup n 𝕜` (unitary matrices of determinant
`1`) is a closed subset of `Matrix n n 𝕜`, for `𝕜 = ℝ` or `ℂ`. -/
theorem isClosed_specialUnitaryGroup :
    IsClosed (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have h : (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) =
      (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) ∩ det ⁻¹' {1} := by
    ext A
    exact mem_specialUnitaryGroup_iff
  rw [h]
  exact (isClosed_unitaryGroup n 𝕜).inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- **The unitary group is compact.** For a finite type `n` and `𝕜 = ℝ` or `ℂ`, the unitary
group `Matrix.unitaryGroup n 𝕜` is a compact subset of `Matrix n n 𝕜`. -/
theorem isCompact_unitaryGroup : IsCompact (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have hK : IsCompact (univ.pi fun _ : n => univ.pi fun _ : n => closedBall (0 : 𝕜) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  exact hK.of_isClosed_subset (isClosed_unitaryGroup n 𝕜) fun U hU i _ j _ =>
    mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)

/-- The unitary group `Matrix.unitaryGroup n 𝕜` is a compact space, for a finite type `n` and
`𝕜 = ℝ` or `ℂ`. -/
instance : CompactSpace (unitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup n 𝕜)

/-- **The special unitary group is compact.** For a finite type `n` and `𝕜 = ℝ` or `ℂ`, the
special unitary group `Matrix.specialUnitaryGroup n 𝕜` is a compact subset of `Matrix n n 𝕜`. -/
theorem isCompact_specialUnitaryGroup :
    IsCompact (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  (isCompact_unitaryGroup n 𝕜).of_isClosed_subset (isClosed_specialUnitaryGroup n 𝕜)
    fun _ hA => specialUnitaryGroup_le_unitaryGroup hA

/-- The special unitary group `Matrix.specialUnitaryGroup n 𝕜` is a compact space, for a finite
type `n` and `𝕜 = ℝ` or `ℂ`. -/
instance : CompactSpace (specialUnitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp (isCompact_specialUnitaryGroup n 𝕜)

/-- **The orthogonal group is compact.** For a finite type `n`, the orthogonal group
`Matrix.orthogonalGroup n ℝ` of real matrices `A` with `Aᵀ A = A Aᵀ = 1` is a compact subset of
`Matrix n n ℝ`. -/
theorem isCompact_orthogonalGroup : IsCompact (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) :=
  isCompact_unitaryGroup n ℝ

/-- **The special orthogonal group is compact.** For a finite type `n`, the special orthogonal
group `Matrix.specialOrthogonalGroup n ℝ` of real orthogonal matrices of determinant `1` is a
compact subset of `Matrix n n ℝ`. -/
theorem isCompact_specialOrthogonalGroup :
    IsCompact (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) :=
  isCompact_specialUnitaryGroup n ℝ

end Matrix
