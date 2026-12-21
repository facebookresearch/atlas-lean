/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyTestTensorPower
import Mathlib.Tactic.NormNum

open BooleanCube Finset StatMech.Probability Filter
open scoped BigOperators Topology

/-- Multiplicativity, with the expected equality stated explicitly. -/
example (f : (Fin 3 → Bool) → ℝ) :
    bnt_qnorm 4 (bnt_noiseOp (1/2) (fun x : Fin 2 × Fin 3 → Bool => ∏ j, f (fun i => x (j,i)))) =
      bnt_qnorm 4 (bnt_noiseOp (1/2) f) ^ 2 :=
  (noisy_test_tensor_power f ⟨2, by norm_num⟩ ⟨4, by norm_num⟩).1 2 (1/2)

/-- Prefactor removal with an explicit target: the zero score with prefactor `2`, where the
empty tensor power `d = 0` is the constant `1`. -/
example (r : ℝ) :
    bnt_qnorm 4 (bnt_noiseOp r (0 : (Fin 1 → Bool) → ℝ)) ≤
      bnt_qnorm 2 (0 : (Fin 1 → Bool) → ℝ) := by
  have h := noisy_test_tensor_power (0 : (Fin 1 → Bool) → ℝ) ⟨2, by norm_num⟩ ⟨4, by norm_num⟩
  refine h.2 (fun _ => r) r tendsto_const_nhds fun _ => ⟨2, fun d => ?_⟩
  rw [h.1 d r]
  rcases d with _ | d
  · simp [bnt_qnorm, bnt_qnormPow, bnt_uexp]
  · have z : bnt_noiseOp r (0 : (Fin 1 → Bool) → ℝ) = 0 := by
      funext x; simp [bnt_noiseOp]
    have n0 : bnt_qnorm 4 (0 : (Fin 1 → Bool) → ℝ) = 0 := by
      simp [bnt_qnorm, bnt_qnormPow, bnt_uexp]
    rw [z, n0, zero_pow (Nat.succ_ne_zero d)]
    exact mul_nonneg (by norm_num) (bnt_qnorm_nonneg _ _)
