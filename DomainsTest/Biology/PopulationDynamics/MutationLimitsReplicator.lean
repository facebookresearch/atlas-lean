/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MutationLimitsReplicator

/-! # Zero payoffs and the zero-mutation boundary -/

open Convexity PopulationDynamics.ReplicatorMutator

private abbrev Profile := Unit → StdSimplex ℝ Bool

-- Only the omitted strategy earns a payoff. Its reconstructed frequency of 1/2 makes the
-- first coordinate -1/4; incorrectly dropping its contribution to the mean would give zero.
example : reducedField (fun _ : Unit => 1) (fun _ _ h => if h = 0 then 0 else 1)
    (fun _ => 1 / 2) ⟨(), 0⟩ = -(1 / 4 : ℝ) := by
  norm_num [reducedField]
  change 1 / 2 * (∑ h : Fin 2, if h = 0 then 0 else
    Fin.snoc (α := fun _ : Fin 2 => ℝ) (fun _ => 1 / 2) (1 / 2) h) = 1 / 4
  rw [Fin.sum_univ_two]
  norm_num [Fin.snoc]

example (c : Profile) (m : ℝ) : IsForwardOrbit (fun _ _ _ => 0) c m (fun _ => c) := by
  intro t _ i h
  simpa [field, meanPayoff] using (hasDerivWithinAt_const t (Set.Ici 0) ((c i).weights h))

-- With zero payoff every state is stationary at zero mutation. With positive mutation the
-- target is the only rest point, even if it is not an interior profile.
example (c x : Profile) : ∀ i h, field (fun _ _ _ => 0) c 0 x i h = 0 := by
  simp [field, meanPayoff]

example (c x : Profile) {M : ℝ} (hM : 0 < M) :
    (∀ i h, field (fun _ _ _ => 0) c M x i h = 0) ↔ x = c := by
  constructor
  · intro h
    funext i
    apply StdSimplex.ext
    ext b
    have hb : (c i).weights b - (x i).weights b = 0 := by
      simpa [field, meanPayoff, hM.ne'] using h i b
    exact (sub_eq_zero.mp hb).symm
  · rintro rfl
    simp [field, meanPayoff]
