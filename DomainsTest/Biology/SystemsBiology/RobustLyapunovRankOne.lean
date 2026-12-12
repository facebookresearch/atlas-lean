/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RobustLyapunovRankOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A product-only species distinguishes the two zero sets

In the network `∅ → X`, `X → Y`, the only reaction–reactant pair is `(1, 0)`.
The candidate `(u-v)²` is locally Lipschitz, is nonnegative, vanishes precisely on the
common kernel, and decreases along the one linear system. Nevertheless it vanishes at
strictly positive rates `(1, 1)` where the species current is `(0, 1)`.
-/

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.SystemsBiology

namespace RobustLyapunovRankOneTest

private def network : ReactionNetwork (Fin 2) (Fin 2) where
  src j i := if j = 1 ∧ i = 0 then 1 else 0
  prod j i := if i = j then 1 else 0

private noncomputable def candidate (r : Fin 2 → ℝ) : ℝ := (r 0 - r 1) ^ 2

private theorem pair_iff (j i : Fin 2) : 0 < network.src j i ↔ j = 1 ∧ i = 0 := by
  simp [network]

private theorem current_zero (r : Fin 2 → ℝ) : speciesCurrent network r 0 = r 0 - r 1 := by
  simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, network, sub_eq_add_neg]

private theorem current_one (r : Fin 2 → ℝ) : speciesCurrent network r 1 = r 1 := by
  simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, network]

private theorem common_zero_set (r : Fin 2 → ℝ) : candidate r = 0 ↔
    ∀ j i, 0 < network.src j i → rankOneVelocity network j i r = 0 := by
  rw [forall_rankOneVelocity_eq_zero_iff]
  constructor
  · rintro hz i ⟨j, hj⟩
    obtain ⟨_, rfl⟩ := (pair_iff j i).mp hj
    simpa [candidate, current_zero] using hz
  · intro h
    have h₀ := h 0 ⟨1, (pair_iff 1 0).mpr ⟨rfl, rfl⟩⟩
    simp [candidate, ← current_zero, h₀]

example : LocallyLipschitz candidate := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  unfold candidate
  fun_prop

example (r : Fin 2 → ℝ) : 0 ≤ candidate r := sq_nonneg _

example (r : Fin 2 → ℝ) : rankOneVelocity network 1 0 r 0 = 0 ∧
    rankOneVelocity network 1 0 r 1 = r 0 - r 1 := by
  simp [rankOneVelocity, current_zero, Pi.single_apply]

/-- For `u' = 0`, `v' = u - v`, the derivative of `(u-v)²` is `-2(u-v)²`. -/
private theorem along_generator {u v : ℝ → ℝ} {D : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u 0 D t) (hv : HasDerivWithinAt v (u t - v t) D t) :
    HasDerivWithinAt (fun s => (u s - v s) ^ 2) (-2 * (u t - v t) ^ 2) D t := by
  convert (hu.sub hv).fun_pow 2 using 1 <;> ring

example {D : Set ℝ} (hD : Convex ℝ D) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ D, HasDerivWithinAt u 0 D t)
    (hv : ∀ t ∈ D, HasDerivWithinAt v (u t - v t) D t) :
    AntitoneOn (fun t => (u t - v t) ^ 2) D := by
  have h t ht := along_generator (hu t ht) (hv t ht)
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD (fun t ht => (h t ht).continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).mono interior_subset)
  intro t _
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

example : ∃ r : Fin 2 → ℝ, (∀ j, 0 < r j) ∧ candidate r = 0 ∧
    (∀ j i, 0 < network.src j i → rankOneVelocity network j i r = 0) ∧
    speciesCurrent network r ≠ 0 := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, by simp [candidate],
    (common_zero_set _).mp (by simp [candidate]), ?_⟩
  intro h
  have he := congrFun h 1
  simpa [current_one] using he

end RobustLyapunovRankOneTest
