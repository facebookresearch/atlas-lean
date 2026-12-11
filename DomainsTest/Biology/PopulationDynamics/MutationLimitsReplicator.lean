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

-- The last frequency is reconstructed before computing the payoff mean: with two types
-- and payoffs (1,0), the first coordinate of the reduced field is p(1-p).
example (v : (Σ _ : Unit, Fin 1) → ℝ) :
    reducedField (fun _ : Unit => 1) (fun _ _ h => if h = 0 then 1 else 0) v ⟨(), 0⟩ =
      v ⟨(), 0⟩ * (1 - v ⟨(), 0⟩) := by
  simp [reducedField, Fin.sum_univ_two]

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
