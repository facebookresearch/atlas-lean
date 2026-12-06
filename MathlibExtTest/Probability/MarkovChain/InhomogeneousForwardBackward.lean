/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for backward vectors and forward–backward marginals of time-inhomogeneous chains

The chain `K` on the states `Fin 2` has natural-number step weights that change with the step:
`![![2, 3], ![5, 7]]` at step `0`, `![![11, 13], ![17, 19]]` at step `1` and
`![![23, 29], ![31, 37]]` from step `2` on. The initial weights are `μ = ![47, 53]` and the
terminal weights `g = ![41, 43]`. All sixteen weights are distinct primes, and no step matrix is
symmetric.

* The backward vectors are evaluated from the definition, for two steps from step `0`, one step
  from step `1` and two steps from step `1`.
* Over the `8` paths `(x₀, x₁, x₂)`, the total weight is `1137758` and the paths through state
  `0` at step `1` weigh `359 · 1010 = 362590`, by the theorems and by brute force. Over `ℚ` the
  share of those paths is `362590 / 1137758`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.MarkovChain.InhomogeneousForwardBackward

open MathlibExt.Probability.InhomogeneousPathSums

/-- Step weights on `Fin 2` that depend on the step: one matrix for step `0`, one for step `1`
and one for every later step. -/
def K (t : ℕ) : Fin 2 → Fin 2 → ℕ :=
  if t = 0 then ![![2, 3], ![5, 7]]
  else if t = 1 then ![![11, 13], ![17, 19]]
  else ![![23, 29], ![31, 37]]

/-- Initial weights. -/
def μ : Fin 2 → ℕ := ![47, 53]

/-- Terminal weights. -/
def g : Fin 2 → ℕ := ![41, 43]

/-! ## The backward vector from its definition -/

/-- No step: the terminal weights, at every starting step. -/
example (t : ℕ) (s : Fin 2) : backwardVec K g 0 t s = g s := rfl

/-- Two steps from step `0`, state `0`: `2 · (11 · 41 + 13 · 43) + 3 · (17 · 41 + 19 · 43)`. -/
example : backwardVec K g 2 0 0 = 6562 := by
  simp [backwardVec, Fin.sum_univ_two, K, g]

/-- Two steps from step `0`, state `1`. -/
example : backwardVec K g 2 0 1 = 15648 := by
  simp [backwardVec, Fin.sum_univ_two, K, g]

/-- One step from step `1`, state `1`: `17 · 41 + 19 · 43`. -/
example : backwardVec K g 1 1 1 = 1514 := by
  simp [backwardVec, Fin.sum_univ_two, K, g]

/-- One step from step `1`, state `0`: `11 · 41 + 13 · 43`. -/
example : backwardVec K g 1 1 0 = 1010 := by
  simp [backwardVec, Fin.sum_univ_two, K, g]

/-- Two steps from step `1`, state `0`: the weights of steps `1` and `2`. -/
example : backwardVec K g 2 1 0 = 61296 := by
  simp [backwardVec, Fin.sum_univ_two, K, g]

/-! ## The theorems on the instance -/

/-- The forward vector at step `1`, state `0`: `47 · 2 + 53 · 5`. -/
example : forwardVec μ K 1 0 = 359 := by
  simp [forwardVec, Fin.sum_univ_two, K, μ]

/-- Peeling off the last step: two steps from step `0` equal one step from step `0` with the
terminal weights `s ↦ ∑ s', K 1 s s' * g s'`. -/
example : backwardVec K g 2 0 = backwardVec K (fun s => ∑ s', K 1 s s' * g s') 1 0 :=
  backwardVec_succ_eq K g 1 0

/-- The backward algorithm gives the total weight `47 · 6562 + 53 · 15648 = 1137758`. -/
example : ∑ x : Fin 3 → Fin 2, pathWeight μ K 2 x * g (x (Fin.last 2)) = 1137758 := by
  rw [sum_pathWeight_mul_eq_sum_mul_backwardVec]
  simp [backwardVec, Fin.sum_univ_two, K, g, μ]

/-- The paths through state `0` at step `1` weigh `forwardVec μ K 1 0 · backwardVec K g 1 1 0`. -/
example : (∑ x : Fin 3 → Fin 2,
      if x 1 = 0 then pathWeight μ K 2 x * g (x (Fin.last 2)) else 0) = 362590 := by
  have h := sum_ite_pathWeight_mul μ K g (n := 2) (t := 1) (by norm_num) 0
  simp only [show (⟨1, by norm_num⟩ : Fin 3) = 1 from rfl] at h
  rw [h]
  simp [forwardVec, backwardVec, Fin.sum_univ_two, K, g, μ]

/-- Brute force over the `8` paths: the total weight. -/
example : ∑ x : Fin 3 → Fin 2, pathWeight μ K 2 x * g (x (Fin.last 2)) = 1137758 := by
  decide

/-- Brute force over the `8` paths: the paths through state `0` at step `1`. -/
example : (∑ x : Fin 3 → Fin 2,
      if x 1 = 0 then pathWeight μ K 2 x * g (x (Fin.last 2)) else 0) = 362590 := by
  decide

/-- Over `ℚ`, the share of the paths through state `0` at step `1`. -/
example : (∑ x : Fin 3 → Fin 2,
      if x 1 = 0 then pathWeight (fun s => (μ s : ℚ)) (fun t s s' => (K t s s' : ℚ)) 2 x *
        (g (x (Fin.last 2)) : ℚ) else 0) /
      ∑ x : Fin 3 → Fin 2, pathWeight (fun s => (μ s : ℚ)) (fun t s s' => (K t s s' : ℚ)) 2 x *
        (g (x (Fin.last 2)) : ℚ) = 362590 / 1137758 := by
  have h := sum_ite_pathWeight_mul_div (fun s => (μ s : ℚ)) (fun t s s' => (K t s s' : ℚ))
    (fun s => (g s : ℚ)) (n := 2) (t := 1) (by norm_num) 0
  simp only [show (⟨1, by norm_num⟩ : Fin 3) = 1 from rfl] at h
  rw [h]
  simp [forwardVec, backwardVec, Fin.sum_univ_two, K, g, μ]
  norm_num

end MathlibExtTest.Probability.MarkovChain.InhomogeneousForwardBackward
