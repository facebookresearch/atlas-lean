/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TKF91Identifiability
import Mathlib.Tactic.NormNum

/-! Tests for the constructive initial-state identifiability of the TKF91 process. With
substitution rate `1`, insertion rate `1`, deletion rate `2` and the uniform nucleotide law, the
expected length from the empty sequence is `1 - e^{-t}`, and at time `0` the first nucleotide of
a one-nucleotide sequence is that nucleotide. -/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.TKF91Identifiability

open WantedExt.Biology.TKF91IdentifiabilityWanted

/-- From the empty sequence, the expected length at time `t ≥ 0` is `1 - e^{-t}`. -/
theorem expectedLength_nil (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (hP : IsTKF91 P 1 1 2 fun _ => 1 / 4) {t : ℝ} (ht : 0 ≤ t) :
    expectedLength P t [] = 1 - Real.exp (-t) := by
  obtain ⟨hlen, -⟩ := constructive_initial_state_identifiability 1 1 2 (fun _ => 1 / 4) one_pos
    one_pos one_lt_two (fun _ => by norm_num) (by norm_num) P hP 0 le_rfl
  rw [(hlen t ht []).2]
  simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_add, beta, gamma]
  norm_num

/-- At time `0`, the first nucleotide of the sequence `[σ]` is `σ`. -/
theorem firstNucleotideProb_zero_singleton (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (hP : IsTKF91 P 1 1 2 fun _ => 1 / 4) (σ : Fin 4) :
    firstNucleotideProb P 0 [σ] σ = 1 := by
  obtain ⟨-, -, -, -, hhead, -⟩ := constructive_initial_state_identifiability 1 1 2
    (fun _ => 1 / 4) one_pos one_pos one_lt_two (fun _ => by norm_num) (by norm_num) P hP 0
    le_rfl
  rw [hhead 0 le_rfl [σ] σ]
  simp [phi, psi, eta]

end DomainsTest.Biology.Phylogenetics.TKF91Identifiability
