/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.SingleSweepBaumWelch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A sparse two-state Baum–Welch step

On the observations `0, 1, 0`, the only positive-weight paths are `000`, `001`, and `011`,
with respective weights `1/27`, `1/72`, and `1/16`. These give independent numerical values
for the final-state counts and the two normalized rows.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace CSLibExtTest.MachineLearning.Sequence.SingleSweepBaumWelch

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw (Normalized)
open CSLibExt.MachineLearning.Sequence.SingleSweepBaumWelch

private noncomputable def model : HMM (Fin 2) (Fin 2) ℝ where
  init s := if s = 0 then 1 else 0
  trans s j := if s = 0 then 1 / 2 else if j = 1 then 1 else 0
  emit s γ := if s = 0 then (if γ = 0 then 2 / 3 else 1 / 3)
    else if γ = 0 then 1 / 4 else 3 / 4

private def obs (t : ℕ) : Fin 2 := if t = 1 then 1 else 0

private theorem stochastic : Normalized model := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; fin_cases s <;> norm_num [model]
  · norm_num [model, Fin.sum_univ_two]
  · intro s j; fin_cases s <;> fin_cases j <;> norm_num [model]
  · intro s; fin_cases s <;> norm_num [model, Fin.sum_univ_two]
  · intro s γ; fin_cases s <;> fin_cases γ <;> norm_num [model]
  · intro s; fin_cases s <;> norm_num [model, Fin.sum_univ_two]

-- The first observation counts once; it cannot contribute a transition or a different symbol.
example : endRow model obs 0 0 (.inl 0) = 0 ∧ endRow model obs 0 0 (.inr 0) = 2 / 3 ∧
    endRow model obs 0 0 (.inr 1) = 0 := by
  norm_num [endRow, sweep, model, obs, Fin.sum_univ_two]

-- Track transition 0 → 1 and emission (0,0) in the same slice. At ending state 0 only 000
-- contributes: it has two such emissions and no such transition.
example :
    let tag : Bool → (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) :=
      fun p => if p then .inl (0, 1) else .inr (0, 0)
    let tab := sweep model obs (fun _ => Finset.univ) tag 2
    tab none 0 = 1 / 27 ∧ tab (some true) 0 = 0 ∧ tab (some true) 1 = 11 / 144 ∧
      tab (some false) 0 = 2 / 27 := by
  norm_num [sweep, model, obs, Fin.sum_univ_two]

private theorem row_zero :
    endRow model obs 2 0 (.inl 0) = 19 / 216 ∧ endRow model obs 2 0 (.inl 1) = 11 / 144 ∧
    endRow model obs 2 0 (.inr 0) = 65 / 432 ∧ endRow model obs 2 0 (.inr 1) = 11 / 216 := by
  norm_num [endRow, sweep, model, obs, Finset.sum_filter, Fin.sum_univ_two]

private theorem obs_likelihood : likelihood model obs 2 = 49 / 432 := by
  rw [likelihood_eq_sum_forward]
  norm_num [forward, model, obs, Fin.sum_univ_two]

-- Compare the posterior M-step specification to numerical ratios without enumerating a posterior.
example :
    posteriorRow model obs 2 0 (.inl 1) / (∑ j, posteriorRow model obs 2 0 (.inl j)) = 33 / 71 ∧
    posteriorRow model obs 2 0 (.inr 0) / (∑ γ, posteriorRow model obs 2 0 (.inr γ)) = 65 / 87 := by
  obtain ⟨ht₀, ht₁, he₀, he₁⟩ := row_zero
  have hl : 0 < likelihood model obs 2 := by rw [obs_likelihood]; norm_num
  have allOut : Finset.univ.filter (model.trans 0 · ≠ 0) = Finset.univ := by
    ext j
    simp [model]
  have ht := transition_update model obs 2 0 stochastic hl (by
    rw [allOut, Fin.sum_univ_two, ht₀, ht₁]; norm_num)
  have he := emission_update model obs 2 0 stochastic hl (by
    rw [Fin.sum_univ_two, he₀, he₁]; norm_num)
  rw [← (ht.1 1).2, ← (he.1 0).2]
  norm_num [allOut, Fin.sum_univ_two, ht₀, ht₁, he₀, he₁]

-- At one observation the transition-row denominator is zero; the emission update still exists.
example : (∑ j, endRow model obs 0 0 (.inl j)) = 0 ∧
    posteriorRow model obs 0 0 (.inr 0) / (∑ γ, posteriorRow model obs 0 0 (.inr γ)) = 1 := by
  have hl : 0 < likelihood model obs 0 := by
    rw [likelihood_eq_sum_forward]
    norm_num [forward, model, obs, Fin.sum_univ_two]
  have he := emission_update model obs 0 0 stochastic hl (by
    norm_num [endRow, sweep, model, obs, Fin.sum_univ_two])
  rw [← (he.1 0).2]
  norm_num [endRow, sweep, model, obs, Fin.sum_univ_two]

-- The reverse edge is absent even though state 1 has positive outgoing mass on this sequence.
example : endRow model obs 2 1 (.inl 0) = 0 ∧ endRow model obs 2 1 (.inl 1) = 1 / 16 := by
  norm_num [endRow, sweep, model, obs, Finset.sum_filter, Fin.sum_univ_two]

end CSLibExtTest.MachineLearning.Sequence.SingleSweepBaumWelch
