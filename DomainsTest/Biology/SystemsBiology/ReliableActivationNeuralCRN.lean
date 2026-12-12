/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.ReliableActivationNeuralCRN
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Boundary and exact equilibrium checks for the unit-smoothed activation -/

@[expose] public section

open ReliableActivation

example : unitSmoothedRelu 0 = 1 := by norm_num [unitSmoothedRelu]

example : HasDerivAt (fun _ : ℝ => (2 : ℝ)) (1 + (3 / 2) * 2 - 2 ^ 2) 0 := by
  rw [show 1 + (3 / 2 : ℝ) * 2 - 2 ^ 2 = 0 by norm_num]
  exact hasDerivAt_const (0 : ℝ) (2 : ℝ)
private noncomputable def oneNode : Cascade (m := 1) (fun _ => 1) where
  drift _ _ y x := 1 + y 0 * x - x ^ 2
  response _ y _ := unitSmoothedRelu (y 0)

-- The same node that refutes a common absorber really does admit one for every fixed input.
example (d : ℝ) (hd : 0 ≤ d) : ∃ K : Set (Fin 2 → Fin 1 → ℝ), IsCompact K ∧
    K ⊆ Set.Ici 0 ∧ ∃ T > (0 : ℝ), ∀ x, oneNode.IsTrajectory (fun _ => d) x →
      ∀ t ≥ T, (fun l => x l t) ∈ K := by
  apply Cascade.input_dependent_absorption (N := oneNode) _ (fun _ => hd)
  intro k i
  refine ⟨2, by norm_num, fun K hK => ?_⟩
  obtain ⟨M, hM, h⟩ := unitSmoothedRelu_quadraticDecay (hK.image (continuous_apply (0 : Fin 1)))
  refine ⟨M, hM, 1 / 2, by norm_num, ?_⟩
  intro y hy z hz
  simpa only [oneNode, Real.rpow_two] using h _ ⟨y, hy, rfl⟩ z hz

end
