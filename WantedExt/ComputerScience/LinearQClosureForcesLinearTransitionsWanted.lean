/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure
public import Mathlib.Data.Matrix.Mul

/-! # Bellman closure of linear Q-functions forces linear transitions (wanted statement)

Proposition 5.1 of Jin, Yang, Wang and Jordan: on finite state and action spaces, if the Bellman
operator of every policy maps the class of linear action-value functions into itself and each
state has two actions with different features, then the transition kernel at the step is linear in
the features. Stated with the library's `linearQClass` and `qPolicyBellman`; the proof is
deferred.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Bellman closure of linear Q-functions forces linear transitions.** Fix an episodic Markov
decision process with finite state space `S`, finite action set `A` and horizon `H`, at a step
`h : Fin H` with deterministic rewards `r h : S × A → ℝ` taking values in `[0, 1]` and a transition
kernel `P h` assigning to each pair `(x, a)` a probability mass function `P h x a` on `S`, and a
feature map `φ : S × A → ℝ^d` (curried, with `ℝ^d = Fin d → ℝ`). Let `𝒬 = linearQClass φ` be the
class of linear action-value functions and `qPolicyBellman (r h) (P h) π` the Bellman operator of
a policy `π : S → A`, whose expectation is `PMF.expect`. Assume that for every `x ∈ S` there are
actions `a, b` with `φ x a ≠ φ x b`. If the Bellman operator of every policy maps `𝒬` into itself,
then there are vectors `μ x' ∈ ℝ^d`, `x' ∈ S`, with `(P h x a x').toReal = φ x a ⬝ᵥ μ x'` for all
`x`, `x'` and `a`, each mass read as a real number and `⬝ᵥ` the dot product on `Fin d → ℝ`: the
transition kernel at step `h` factors through the features as in a linear MDP. The conclusion is
this factorization only; it makes no claim about the normalization of `μ` or the reward. The
σ-algebra hypotheses on `S` are the side conditions of `PMF.expect`, not stated on the page. The
page notes that linear realizability of a single value function does not give this factorization.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Proposition 5.1 with Eq. (8), proved in
Appendix A. -/
theorem_wanted linear_q_closure_forces_linear_transitions
    {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    {H d : ℕ} (h : Fin H)
    (r : Fin H → S → A → ℝ) (P : Fin H → S → A → PMF S)
    (φ : S → A → Fin d → ℝ)
    (hr : ∀ x a, r h x a ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ x, ∃ a b, φ x a ≠ φ x b)
    (hclosed : ∀ π : S → A,
      qPolicyBellman (r h) (P h) π '' linearQClass φ ⊆ linearQClass φ) :
    ∃ μ : S → Fin d → ℝ, ∀ x x' a, (P h x a x').toReal = φ x a ⬝ᵥ μ x'

end Cslib.Algorithms.Lean.MarkovDecision
