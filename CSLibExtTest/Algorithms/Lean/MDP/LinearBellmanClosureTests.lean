/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for the Bellman closure of linear action values

* Against a Dirac kernel at `y`, the Bellman operator of `π` adds `Q y (π y)` to the reward, and
  it agrees with the undiscounted `qValue` of `MDP.ofPMF`.
* `MDP.ofPMF r P` is stochastic, so its finite-horizon value is the optimal value: a policy
  attains it and none exceeds it.
* Tabular features on two states and two actions, `φ x a` the indicator of the pair `(x, a)`:
  every action-value function is linear, so the Bellman operator of every policy maps the linear
  class into itself whatever the reward and the kernel, and the two actions at each state have
  different features. The hypotheses of `exists_linear_transition_of_bellman_closed` can thus
  hold together, for every kernel on two states.
* A kernel linear in features that vanish at an action gives every next state mass `0` after it,
  which no probability mass function does: the mechanism of the counterexample in
  `exists_realizable_not_linear_transition`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearBellmanClosureTest

open Cslib.Algorithms.Lean.MarkovDecision

theorem qPolicyBellman_pure (r : Fin 2 → Fin 2 → ℝ) (π : Fin 2 → Fin 2)
    (Q : Fin 2 → Fin 2 → ℝ) (y x a : Fin 2) :
    qPolicyBellman r (fun _ _ => PMF.pure y) π Q x a = r x a + Q y (π y) := by
  fin_cases y <;> simp [qPolicyBellman, PMF.expect_eq_sum, PMF.pure_apply, Fin.sum_univ_two]

example (r : Fin 2 → Fin 2 → ℝ) (π : Fin 2 → Fin 2) (Q : Fin 2 → Fin 2 → ℝ) (y x a : Fin 2) :
    qValue (MDP.ofPMF r fun _ _ => PMF.pure y) 1 (fun x' => Q x' (π x')) x a =
      r x a + Q y (π y) := by
  rw [← qPolicyBellman_eq_qValue, qPolicyBellman_pure]

/-- The finite-horizon value of `MDP.ofPMF r P`, used for the optimal action values in
`exists_realizable_not_linear_transition`, is attained by a policy, and no policy exceeds it. -/
example (r : Fin 2 → Fin 2 → ℝ) (P : Fin 2 → Fin 2 → PMF (Fin 2)) :
    ∃ π : ℕ → Fin 2 → Fin 2,
      (∀ k s, FiniteHorizon.finiteHorizonPolicyValue (MDP.ofPMF r P) 1 π k s =
        FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k s) ∧
      ∀ (π' : ℕ → Fin 2 → Fin 2) k s,
        FiniteHorizon.finiteHorizonPolicyValue (MDP.ofPMF r P) 1 π' k s ≤
          FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k s :=
  FiniteHorizon.exists_finiteHorizonOptimalPolicy _ _ (MDP.stochastic_ofPMF r P) zero_le_one

/-- The tabular features on two states and two actions: `φ x a` is the indicator of `(x, a)`. -/
noncomputable def tabular : Fin 2 → Fin 2 → Fin (2 * 2) → ℝ :=
  fun x a => Pi.single (finProdFinEquiv (x, a)) 1

theorem linearQClass_tabular : linearQClass tabular = Set.univ := by
  refine Set.eq_univ_of_forall fun Q => mem_linearQClass.mpr ?_
  refine ⟨fun j => Q (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2, fun x a => ?_⟩
  simp [tabular, single_dotProduct]

theorem tabular_ne (x : Fin 2) : tabular x 0 ≠ tabular x 1 := by
  intro h
  have h' := congr_fun h (finProdFinEquiv (x, 0))
  simp only [tabular, Pi.single_eq_same] at h'
  rw [Pi.single_eq_of_ne] at h'
  · exact one_ne_zero h'
  · intro hj
    exact absurd (congrArg Prod.snd (finProdFinEquiv.injective hj)) (by simp)

theorem bellman_closed_tabular (r : Fin 2 → Fin 2 → ℝ) (P : Fin 2 → Fin 2 → PMF (Fin 2))
    (π : Fin 2 → Fin 2) : qPolicyBellman r P π '' linearQClass tabular ⊆ linearQClass tabular := by
  rw [linearQClass_tabular]
  exact Set.subset_univ _

example (r : Fin 2 → Fin 2 → ℝ) (P : Fin 2 → Fin 2 → PMF (Fin 2)) :
    ∃ μ : Fin 2 → Fin (2 * 2) → ℝ, ∀ x x' a, (P x a x').toReal = tabular x a ⬝ᵥ μ x' :=
  exists_linear_transition_of_bellman_closed r P tabular (fun x => ⟨0, 1, tabular_ne x⟩)
    (bellman_closed_tabular r P)

example {S A : Type} [Fintype S] [Nonempty S] {d : ℕ} (P : S → A → PMF S)
    (φ : S → A → Fin d → ℝ) (a₀ : A) (h₀ : ∀ x, φ x a₀ = 0) :
    ¬ ∃ μ : S → Fin d → ℝ, ∀ x x' a, (P x a x').toReal = φ x a ⬝ᵥ μ x' := by
  rintro ⟨μ, hμ⟩
  obtain ⟨x⟩ := ‹Nonempty S›
  have hzero : ∀ x', P x a₀ x' = 0 := fun x' => by
    have h := hμ x x' a₀
    rw [h₀, zero_dotProduct] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (PMF.apply_ne_top _ _)
  have hsum : ∑ x', P x a₀ x' = 1 := (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  simp [hzero] at hsum

end Cslib.Algorithms.Lean.MarkovDecision.LinearBellmanClosureTest
