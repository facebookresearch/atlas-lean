/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.ClosedClass

open Matrix

namespace MathlibExt.Probability.FiniteMarkovChainConvergence

-- A periodic closed class `0 ↔ 1` and one transient state `2 → 0`.
private def next (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

private noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if j = next i then 1 else 0

example : ∃ π : Fin 3 → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧ π ᵥ* P = π ∧ π 2 = 0 ∧
    ∀ ρ : Fin 3 → ℝ, (∀ i, 0 ≤ ρ i) → (∑ i, ρ i) = 1 → ρ ᵥ* P = ρ → ρ = π := by
  let S : Set (Fin 3) := {0, 1}
  have hstoch : P ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ => by unfold P; split <;> norm_num,
      fun i => by simp [P]⟩
  have edge (i : Fin 3) : Relation.ReflTransGen (fun a b => 0 < P a b) i (next i) :=
    .single (by simp [P])
  have hclosed : ∀ i ∈ S, ∀ j ∉ S, P i j = 0 := by
    intro i hi j hj
    have hn : next i ∈ S := by unfold next S; split <;> simp
    simp [P, show j ≠ next i from fun h => hj (h.symm ▸ hn)]
  have hcomm : ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen (fun a b => 0 < P a b) i j := by
    intro i hi j hj
    have hi' : i = 0 ∨ i = 1 := by simpa [S] using hi
    have hj' : j = 0 ∨ j = 1 := by simpa [S] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact .refl
    · exact edge 0
    · exact edge 1
    · exact .refl
  have hreach (i : Fin 3) : ∃ j ∈ S, Relation.ReflTransGen (fun a b => 0 < P a b) i j :=
    ⟨next i, by unfold next S; split <;> simp, edge i⟩
  obtain ⟨π, hπ, hsum, hstat, hout, hu⟩ :=
    exists_unique_stationary_of_closed hstoch ⟨0, by simp [S]⟩ hclosed hcomm hreach
  refine ⟨π, hπ, hsum, hstat, hout 2 ?_, hu⟩
  decide

end MathlibExt.Probability.FiniteMarkovChainConvergence
