/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public meta import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation
public import CSLibExt.MachineLearning.StochasticApproximation.ScaledIterate

/-!
# Q-form Bellman operator tests

Executed fixtures over `ℚ` on the three-state maintenance MDP of the value-iteration tests:
the pinned optimal action values `Q*` solve the Q-Bellman equation exactly, their state maxima
are the optimal values `V*`, and the greedy actions are the optimal policy. A one-state model
checks the contraction constant is attained. Closed checks instantiate the consumer fit into
the asynchronous stochastic approximation interface, two hypothesis-necessity cases, and the
closed form of `optimalQ` on the one-state model.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

private abbrev St := Fin 3
private abbrev Ac := Fin 2

/-- States: good, worn, broken; actions: run, repair. -/
private meta def machine : MDP St Ac ℚ where
  reward := ![![3, 1], ![2, 0], ![-1, -4]]
  prob := ![![![1/2, 1/2, 0], ![1, 0, 0]],
    ![![0, 1/2, 1/2], ![3/4, 1/4, 0]],
    ![![0, 0, 1], ![1/2, 1/2, 0]]]

private meta def γm : ℚ := 9 / 10

/-- The pinned optimal action values, computed offline. -/
private meta def Qstar : St × Ac → ℚ
  | (0, 0) => 930 / 49
  | (0, 1) => 886 / 49
  | (1, 0) => 14533 / 980
  | (1, 1) => 810 / 49
  | (2, 0) => 4793 / 490
  | (2, _) => 587 / 49

private meta def Vstar : St → ℚ := ![930 / 49, 810 / 49, 587 / 49]

/-- The sup distance on `St × Ac → ℚ`. -/
private meta def supDistQ (Q R : St × Ac → ℚ) : ℚ :=
  (List.finRange 3 ×ˢ List.finRange 2).foldl (fun m p => max m |Q p - R p|) 0

#eval do
  unless supDistQ (qBellman machine γm Qstar) Qstar == 0 do
    throw (IO.userError "Q* does not solve the Q-Bellman equation")
  unless (List.finRange 3).all fun s => qMax Qstar s == Vstar s do
    throw (IO.userError "state maxima of Q* are not V*")
  unless Qstar (0, 0) > Qstar (0, 1) && Qstar (1, 1) > Qstar (1, 0) &&
      Qstar (2, 1) > Qstar (2, 0) do
    throw (IO.userError "greedy actions are not the optimal policy (run, repair, repair)")
  IO.println "maintenance MDP: Q* solves T Q = Q exactly; qMax Q* = V*; greedy = optimal"

/-- One state, one action, reward 1, certain self-loop. -/
private meta def single : MDP (Fin 1) (Fin 1) ℚ where
  reward := fun _ _ => 1
  prob := fun _ _ _ => 1

#eval do
  let γ : ℚ := 1 / 2
  let Q : Fin 1 × Fin 1 → ℚ := fun _ => 3
  let Q' : Fin 1 × Fin 1 → ℚ := fun _ => 1
  let d := |qBellman single γ Q (0, 0) - qBellman single γ Q' (0, 0)|
  unless d == γ * |Q (0, 0) - Q' (0, 0)| do
    throw (IO.userError "contraction constant is not tight on the one-state model")
  IO.println "one-state model: contraction constant γ is attained"

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

/-- **Consumer fit.** The growth adapter feeds `abs_apply_le_of_growth` with unit weights,
`F = qBellman M γ`, `β = γ` and the reward norm as `D`, with box parameters from
`exists_boxParams`. -/
theorem tQ2_consumer_fit {M : MDP St Ac ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (Q : St × Ac → ℝ) (p : St × Ac) :
    ∃ G₀ ε, 0 < G₀ ∧ 0 < ε ∧ (1 + ε) * (γ * G₀ +
        weightedMaxNorm (fun _ => 1) (fun p : St × Ac => M.reward p.1 p.2)) ≤ G₀ ∧
      ∀ g, G₀ ≤ g → weightedMaxNorm (fun _ => 1) Q ≤ (1 + ε) * g →
        |qBellman M γ Q p| ≤ g := by
  obtain ⟨G₀, ε, hG₀, hε, hpar⟩ := exists_boxParams hγ0 hγ1
  refine ⟨G₀, ε, hG₀, hε, hpar, fun g hg hQ => ?_⟩
  have h := abs_apply_le_of_growth (v := fun _ => 1) (fun _ => one_pos) hγ0
    (fun Q => weightedMaxNorm_qBellman_le hM hγ0 Q) hG₀ hε hpar hg hQ p
  simpa using h

/-- **The stochastic hypothesis is necessary for the pointwise bound.** A one-state model
with transition mass `2` doubles the discounted difference. -/
theorem tQ4_needs_stochastic :
    ∃ (M : MDP (Fin 1) (Fin 1) ℝ) (Q Q' : Fin 1 × Fin 1 → ℝ),
      ¬ M.Stochastic ∧ (∀ p, |Q p - Q' p| ≤ 1) ∧
        (1 / 2 : ℝ) < |qBellman M (1 / 2) Q (0, 0) - qBellman M (1 / 2) Q' (0, 0)| := by
  refine ⟨⟨fun _ _ => 0, fun _ _ _ => 2⟩, fun _ => 1, fun _ => 0, ?_, ?_, ?_⟩
  · rintro ⟨-, hsum⟩
    have h2 := hsum 0 0
    simp only [Fin.sum_univ_one] at h2
    norm_num at h2
  · intro p
    norm_num
  · rw [qBellman_apply, qBellman_apply]
    simp only [Finset.sup'_const, Fin.sum_univ_one]
    norm_num

/-- **The discount hypothesis is necessary for uniqueness.** At `γ = 1` a one-state model
with zero rewards has two constant fixed points. -/
theorem tQ5_needs_gamma_lt_one :
    ∃ (M : MDP (Fin 1) (Fin 1) ℝ), M.Stochastic ∧
      qBellman M 1 (fun _ : Fin 1 × Fin 1 => (0 : ℝ)) = (fun _ : Fin 1 × Fin 1 => (0 : ℝ)) ∧
        qBellman M 1 (fun _ : Fin 1 × Fin 1 => (1 : ℝ)) = (fun _ : Fin 1 × Fin 1 => (1 : ℝ)) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ _ => 1⟩, ?_, ?_, ?_⟩
  · refine ⟨fun s a s' => zero_le_one, fun s a => ?_⟩
    simp only [Fin.sum_univ_one]
  · refine funext fun ⟨s, a⟩ => ?_
    rw [qBellman_apply]
    simp only [Finset.sup'_const, Fin.sum_univ_one]
    norm_num
  · refine funext fun ⟨s, a⟩ => ?_
    rw [qBellman_apply]
    simp only [Finset.sup'_const, Fin.sum_univ_one]
    norm_num

/-- **Closed form on the one-state model.** With reward `r` and a certain self-loop, the
optimal action value is the constant `r / (1 - γ)`. -/
theorem tQ6_optimalQ_single (r γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hM : (⟨fun _ _ => r, fun _ _ _ => 1⟩ : MDP (Fin 1) (Fin 1) ℝ).Stochastic) :
    optimalQ ⟨fun _ _ => r, fun _ _ _ => 1⟩ γ hM hγ0 hγ1 = fun _ => r / (1 - γ) := by
  have hne : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  have hfix : qBellman (⟨fun _ _ => r, fun _ _ _ => 1⟩ : MDP (Fin 1) (Fin 1) ℝ) γ
      (fun _ => r / (1 - γ)) = fun _ => r / (1 - γ) := by
    refine funext fun ⟨s, a⟩ => ?_
    rw [qBellman_apply]
    simp only [Finset.sup'_const, Fin.sum_univ_one]
    field_simp
    ring
  exact (eq_optimalQ_of_qBellman_eq hM hγ0 hγ1 hfix).symm

#print axioms qBellman_apply
#print axioms abs_qBellman_sub_le
#print axioms qBellman_contracting
#print axioms optimalQ
#print axioms qBellman_optimalQ
#print axioms weightedMaxNorm_qBellman_le

end Cslib.Algorithms.Lean.MarkovDecision
