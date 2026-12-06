/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for the bridges from the shared random-walk definitions

Checks of `walkMatrix_eq_walkMatrix_inv`, `walkMatrix_pow_apply`,
`walkDistToUniform_eq_tvDist_convPow` and `pairStepLaw_swap_eq_randomTransposition`.
-/

module

import MathlibExt.Probability.SymmetricGroupRandomWalkBridge
import Mathlib.Data.Fintype.Perm

namespace MathlibExtTest.SymmetricGroupRandomWalkBridge

open MathlibExt.Probability.SymmetricGroupRandomWalkShared
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.RepresentationTheory.FourierTransformFiniteGroup (convPow)
open MathlibExt.Probability.RandomWalkFiniteGroup (uniform randomTransposition)

/-- On a 3-cycle and a transposition, the shared entry is the column-convention entry at the
inverses. -/
private theorem test_walk_inv (μ : Equiv.Perm (Fin 3) → ℝ) :
    walkMatrix μ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1) =
      MathlibExt.Probability.RandomWalkFiniteGroup.walkMatrix μ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹
        (Equiv.swap (0 : Fin 3) 1)⁻¹ :=
  walkMatrix_eq_walkMatrix_inv μ _ _

#print axioms test_walk_inv

/-- One step from the identity: the entry is the step law itself. -/
private theorem test_pow_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] (μ : G → ℝ)
    (y : G) : (walkMatrix μ ^ 1) 1 y = convPow μ 1 y := by
  rw [walkMatrix_pow_apply, inv_one, one_mul]

#print axioms test_pow_one

/-- The step law of the random-transposition limit-profile problem is `randomTransposition n`,
so its distance to uniform is the quantity bounded by the Diaconis–Shahshahani theorems. -/
private theorem test_dist_randomTransposition (n : ℕ) [NeZero n] (t : ℕ) :
    walkDistToUniform (pairStepLaw (fun ij : Fin n × Fin n => Equiv.swap ij.1 ij.2)) t =
      tvDist (convPow (randomTransposition n) t) (uniform (Equiv.Perm (Fin n))) := by
  rw [walkDistToUniform_eq_tvDist_convPow, pairStepLaw_swap_eq_randomTransposition]

#print axioms test_dist_randomTransposition

/-- Two positions: the identity gets mass `1/2`, as `randomTransposition 2` gives it. -/
private theorem test_pair_swap_two_id :
    pairStepLaw (fun ij : Fin 2 × Fin 2 => Equiv.swap ij.1 ij.2) 1 = 1 / 2 := by
  rw [pairStepLaw_swap_eq_randomTransposition]
  simp [randomTransposition]

#print axioms test_pair_swap_two_id

/-- Three positions: a transposition gets mass `2/9`. -/
private theorem test_pair_swap_three :
    pairStepLaw (fun ij : Fin 3 × Fin 3 => Equiv.swap ij.1 ij.2) (Equiv.swap (0 : Fin 3) 1) =
      2 / 9 := by
  rw [pairStepLaw_swap_eq_randomTransposition]
  have h1 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
  simp only [randomTransposition, h1, h2, ↓reduceIte]
  norm_num

#print axioms test_pair_swap_three

end MathlibExtTest.SymmetricGroupRandomWalkBridge
