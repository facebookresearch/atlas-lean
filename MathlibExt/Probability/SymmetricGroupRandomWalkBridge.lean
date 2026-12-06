/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bridges from the shared card-shuffling definitions to the finite-group random walk API

For every `μ : G → ℝ`, `SymmetricGroupRandomWalkShared.walkMatrix μ x y = μ (x⁻¹ * y)` is
`RandomWalkFiniteGroup.walkMatrix μ x y = μ (x * y⁻¹)` reindexed by inversion. For a step law
(`μ ≥ 0`, `∑ μ = 1`), the first has the laws of the walk by right multiplication as its rows, and
the second has those of the walk by left multiplication as its columns. This module relates
the two conventions and identifies `walkDistToUniform` and the swap instance of `pairStepLaw`
with the objects that `GroupWalkTrace` and the random-transposition bounds are stated for:

* `walkMatrix_eq_walkMatrix_inv`: the shared matrix is the column matrix reindexed by inversion;
* `walkMatrix_pow_apply`: `(walkMatrix μ ^ t) x y = convPow μ t (x⁻¹ * y)`;
* `walkDistToUniform_eq_tvDist_convPow`:
  `walkDistToUniform μ t = tvDist (convPow μ t) (uniform G)`;
* `pairStepLaw_swap_eq_randomTransposition`: for `n ≠ 0`, the law of the transposition of a
  uniform pair of positions is `randomTransposition n`.
-/

module

public import MathlibExt.Probability.SymmetricGroupRandomWalkShared
public import MathlibExt.Probability.GroupWalkTrace

@[expose] public section

namespace MathlibExt.Probability.SymmetricGroupRandomWalkShared

open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.RepresentationTheory.FourierTransformFiniteGroup (convPow)
open MathlibExt.Probability.RandomWalkFiniteGroup (uniform randomTransposition
  randomTransposition_eq_expect)

section Walk

variable {G : Type*} [Group G]

/-- For every `μ : G → ℝ`, the shared matrix is `RandomWalkFiniteGroup.walkMatrix μ` reindexed by
inversion. For a step law (`μ ≥ 0`, `∑ μ = 1`), the first has the laws of the walk by right
multiplication as its rows, and the second has those of the walk by left multiplication as its
columns. -/
theorem walkMatrix_eq_walkMatrix_inv (μ : G → ℝ) (x y : G) :
    walkMatrix μ x y = RandomWalkFiniteGroup.walkMatrix μ x⁻¹ y⁻¹ := by
  simp [walkMatrix, RandomWalkFiniteGroup.walkMatrix]

variable [Fintype G] [DecidableEq G]

/-- For every `μ : G → ℝ`, the entries of the powers of the shared matrix are convolution powers
of `μ`: `(walkMatrix μ ^ t) x y = convPow μ t (x⁻¹ * y)`. -/
theorem walkMatrix_pow_apply (μ : G → ℝ) (t : ℕ) (x y : G) :
    (walkMatrix μ ^ t) x y = convPow μ t (x⁻¹ * y) := by
  have hM : walkMatrix μ =
      Matrix.reindexAlgEquiv ℝ ℝ (Equiv.inv G) (RandomWalkFiniteGroup.walkMatrix μ) := by
    ext a b
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, walkMatrix_eq_walkMatrix_inv]
  rw [hM, ← map_pow, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    RandomWalkFiniteGroup.walkMatrix_pow_apply]
  simp

/-- The distance `walkDistToUniform μ t` is the total variation distance between the `t`-th
convolution power of `μ` and the uniform distribution, for every `μ : G → ℝ`, as in
`GroupWalkTrace` and the random-transposition bounds. -/
theorem walkDistToUniform_eq_tvDist_convPow (μ : G → ℝ) (t : ℕ) :
    walkDistToUniform μ t = tvDist (convPow μ t) (uniform G) := by
  unfold walkDistToUniform uniform
  congr 1
  · funext y
    rw [walkMatrix_pow_apply, inv_one, one_mul]
  · funext _
    rw [one_div]

end Walk

/-- For `n ≠ 0`, the law of the transposition of a uniform pair of positions, the identity when
the two positions agree, is the random-transposition measure. -/
theorem pairStepLaw_swap_eq_randomTransposition (n : ℕ) [NeZero n] :
    pairStepLaw (fun ij : Fin n × Fin n => Equiv.swap ij.1 ij.2) = randomTransposition n := by
  funext σ
  rw [randomTransposition_eq_expect]
  unfold pairStepLaw
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_div, div_div, sq]

end MathlibExt.Probability.SymmetricGroupRandomWalkShared
