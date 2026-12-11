/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.SwitchingTemporalFixation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary and order checks for alternating-network fixation -/

open Finset Matrix SwitchingTemporalFixation
open Domains.Biology.Ecology.BdDbMoran

namespace SwitchingTemporalFixationTest

-- With one vertex the initial mutant already occupies the entire population.
example (A B : Network (Fin 1)) {r : ℝ} (hr : 0 < r) {t : ℕ} (ht : t ≠ 0) :
    fixation A B r t = 1 := by
  have hc : JointlyConnected A B := ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  obtain ⟨_, hu, _⟩ := (fixation_system_iff A B hr ht hc _).mp rfl
  have h : ({0} : Finset (Fin 1)) = univ := by decide
  rw [fixation, Fin.sum_univ_one, h, hu, Fintype.card_fin, Nat.cast_one, div_one]

-- A zero-length block does nothing; in particular it is not a fast-switching limit.
example (A B : Network (Fin 2)) : period A B 1 0 = 1 := by simp [period]

-- Switching against the complete positive kernel restores connectivity even if the first phase
-- is irregular or disconnected. Neutrality is an assertion about uniform seeding.
private def mixing : Network (Fin 3) where
  weight := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  symm := rfl
  strength_pos := by intro i; norm_num

example (A : Network (Fin 3)) : fixation A mixing 1 2 = 1 / 3 := by
  have hpos (i j : Fin 3) : 0 < (A.weight + mixing.weight) i j := by
    change 0 < A.weight i j + 1
    linarith [A.nonneg i j]
  have htop : (SimpleGraph.fromRel fun i j => 0 < (A.weight + mixing.weight) i j) = ⊤ := by
    ext i j
    rw [SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    exact ⟨And.left, fun hij => ⟨hij, Or.inl (hpos i j)⟩⟩
  have hc : JointlyConnected A mixing := by
    unfold JointlyConnected
    rw [htop]
    exact SimpleGraph.connected_top
  simpa using neutral_fixation A mixing (t := 2) (by decide) hc

-- A sure switch updates on the current graph and takes continuation values in the other phase.
example (A B : Network (Fin 3)) (r : ℝ) (f : Bool → Finset (Fin 3) → ℝ) :
    markovStep A B r 1 f false = bdMatrix A.weight r *ᵥ f true := by
  funext S
  simp [markovStep, mulVec, dotProduct]

-- A zero switch probability leaves the phase unchanged, not the mutant configuration.
example (A B : Network (Fin 3)) (r : ℝ) (f : Bool → Finset (Fin 3) → ℝ) :
    markovStep A B r 0 f true = bdMatrix B.weight r *ᵥ f true := by
  funext S
  simp [markovStep, mulVec, dotProduct]

end SwitchingTemporalFixationTest
