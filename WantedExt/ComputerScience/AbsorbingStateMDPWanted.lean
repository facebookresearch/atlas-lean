/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- The MDP obtained by making `s` absorbing with reward `(1 - γ) * u` for every action.
Rewards and outgoing transitions at every other state are unchanged. -/
noncomputable def absorbingMDP {S A : Type*} (M : MDP S A ℝ) (γ : ℝ) (s : S)
    (u : ℝ) : MDP S A ℝ := by
  classical
  exact {
    reward := fun t a => if t = s then (1 - γ) * u else M.reward t a
    prob := fun t a t' => if t = s then (if t' = s then 1 else 0) else M.prob t a t'
  }

/-- Making a state absorbing preserves stochasticity of the transition kernel. -/
theorem absorbingMDP_stochastic {S A : Type*} [Fintype S] (M : MDP S A ℝ)
    (hM : M.Stochastic) (γ : ℝ) (s : S) (u : ℝ) :
    (absorbingMDP M γ s u).Stochastic := by
  classical
  constructor
  · intro t a t'
    by_cases h : t = s
    · simp only [absorbingMDP, h, ite_true]
      split <;> norm_num
    · simpa [absorbingMDP, h] using hM.1 t a t'
  · intro t a
    by_cases h : t = s
    · simp [absorbingMDP, h]
    · simpa [absorbingMDP, h] using hM.2 t a

/-- **Absorbing-state MDP lemma.** For a discounted MDP with a finite state set and a nonempty
finite action set, stochastic transitions, real rewards and `0 < γ < 1`, making state `s`
absorbing with reward `(1 - γ) * u` pins every deterministic stationary policy's value
at `s` to `u`. Choosing `u` to be the original optimal value at `s` preserves the entire
optimal value function; choosing the original value of a policy at `s` preserves that
policy's entire value function. Changing `u` to `u'` changes both optimal and policy
action-value functions by at most `|u - u'|` in the sup norm on state/action pairs.

Source: A. Agarwal, S. Kakade and L. F. Yang, "Model-Based Reinforcement Learning with a
Generative Model is Minimax Optimal", COLT 2020, PMLR 125, 67–83, Section 4.2,
Lemmas 8–9 and their proofs:
https://proceedings.mlr.press/v125/agarwal20b.html.
This is the deterministic stationary specialization of the source's stationary-policy
statements; nonemptiness of the action set makes the Bellman maximum well-defined. -/
theorem_wanted absorbingMDP_values {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (s : S) :
    let V := optimalValue M γ hM hγ0.le hγ1
    let W := fun π : S → A => policyValue M γ hM hγ0.le hγ1 π
    let Vₛ := fun u : ℝ => optimalValue (absorbingMDP M γ s u) γ
      (absorbingMDP_stochastic M hM γ s u) hγ0.le hγ1
    let Wₛ := fun (u : ℝ) (π : S → A) => policyValue (absorbingMDP M γ s u) γ
      (absorbingMDP_stochastic M hM γ s u) hγ0.le hγ1 π
    let Qₛ := fun (u : ℝ) (p : S × A) =>
      qValue (absorbingMDP M γ s u) γ (Vₛ u) p.1 p.2
    let Rₛ := fun (u : ℝ) (π : S → A) (p : S × A) =>
      qValue (absorbingMDP M γ s u) γ (Wₛ u π) p.1 p.2
    (∀ (u : ℝ) (π : S → A), Wₛ u π s = u) ∧
      V = Vₛ (V s) ∧
      (∀ π : S → A, W π = Wₛ (W π s) π) ∧
      (∀ u u' : ℝ, ‖Qₛ u - Qₛ u'‖ ≤ |u - u'|) ∧
      (∀ (u u' : ℝ) (π : S → A), ‖Rₛ u π - Rₛ u' π‖ ≤ |u - u'|)

end Cslib.Algorithms.Lean.MarkovDecision
