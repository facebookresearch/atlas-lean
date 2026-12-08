/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman
public import CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure
public import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Tests for the Q-function Bellman operator of a stochastic policy

* The policy average `𝔼_π Q (x)` is Mathlib's convex combination `iConvexComb` of the values
  `Q (x, ·)` with the weights `π(· | x)`, and the expected reward `policyReward M π` is the
  average of the reward. The average of a constant Q-function is that constant, and under the
  Dirac policy of `σ : S → A` it evaluates `Q (x, σ x)`; so the Bellman operator of a Dirac
  policy is `r(x, a) + γ ∑ x', P(x' | x, a) Q(x', σ x')`, and for `γ = 1` on `MDP.ofPMF r P` it
  is the deterministic-policy operator `qPolicyBellman r P σ` of
  `CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure`.
* The operator is affine: `T^π Q - T^π Q' = γ P^π (Q - Q')`. For a stochastic `M` the rows of
  `P^π` sum to `1` (`stateActionKernel_mem`): `P^π 1 = 1`, so adding a constant `c` to `Q` adds
  `γ c` to `T^π Q`.
* Mathlib's norm on Q-functions is the sup norm: `‖Q‖ = max_{x,a} |Q (x, a)|` for nonempty `S`
  and `A`.
* On two states and two actions (`Bool`), where the action names the next state, the uniform
  policy gives `T^π Q (false, true) = 3/2` for `γ = 1/2`, the reward `1` of action `true` and
  `Q = 2` exactly at the action `true`; both forms of `P^π Q` give `1` there.
* A negative control: with transition values `1` for every next state, which are not
  stochastic, the rows of `P^π` sum to `2`, so `P^π` is not row-stochastic.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticQBellmanTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Finset Matrix Convexity StochasticPolicy

/-! ## Averages and Dirac policies -/

example {S A : Type*} [Fintype A] (π : StochasticPolicy S A) (Q : S × A → ℝ) (x : S) :
    π.expect Q x = (π x).iConvexComb fun a => Q (x, a) := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp [StochasticPolicy.expect, StochasticPolicy.prob]

example {S A : Type*} [Fintype A] (M : MDP S A ℝ) (π : StochasticPolicy S A) :
    policyReward M π = π.expect (Function.uncurry M.reward) :=
  rfl

theorem expect_const {S A : Type*} [Fintype A] (π : StochasticPolicy S A) (c : ℝ) (x : S) :
    π.expect (fun _ => c) x = c := by
  rw [StochasticPolicy.expect, ← Finset.sum_mul, π.sum_prob, one_mul]

theorem expect_ofDet {S A : Type*} [Fintype A] [DecidableEq A] (σ : S → A) (Q : S × A → ℝ)
    (x : S) : (ofDet σ).expect Q x = Q (x, σ x) := by
  simp [StochasticPolicy.expect, ofDet_prob]

theorem stochQBellman_ofDet {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (M : MDP S A ℝ) (γ : ℝ) (σ : S → A) (Q : S × A → ℝ) (x : S) (a : A) :
    stochQBellman M γ (ofDet σ) Q (x, a) =
      M.reward x a + γ * ∑ x', M.prob x a x' * Q (x', σ x') := by
  simp only [stochQBellman_apply, qValue, expect_ofDet]

/-- For `γ = 1`, the Bellman operator of the Dirac policy of `σ` on `MDP.ofPMF r P` is the
deterministic-policy operator `qPolicyBellman r P σ`. -/
example {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (r : S → A → ℝ) (P : S → A → PMF S) (σ : S → A)
    (Q : S → A → ℝ) (x : S) (a : A) :
    stochQBellman (MDP.ofPMF r P) 1 (ofDet σ) (Function.uncurry Q) (x, a) =
      qPolicyBellman r P σ Q x a := by
  rw [qPolicyBellman_eq_qValue, stochQBellman_apply]
  congr 1
  funext x'
  rw [expect_ofDet, Function.uncurry_apply_pair]

/-! ## Affinity and constant shifts -/

example {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A ℝ) (γ : ℝ) (π : StochasticPolicy S A)
    (Q Q' : S × A → ℝ) :
    stochQBellman M γ π Q - stochQBellman M γ π Q' = γ • (stateActionKernel M π *ᵥ (Q - Q')) := by
  simp only [stochQBellman, mulVec_sub, smul_sub]
  abel

example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {M : MDP S A ℝ}
    (hM : M.Stochastic) (π : StochasticPolicy S A) : stateActionKernel M π *ᵥ 1 = 1 := by
  funext p
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  exact sum_row_of_mem_rowStochastic (stateActionKernel_mem hM π) p

theorem stochQBellman_add_const {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ) (π : StochasticPolicy S A)
    (Q : S × A → ℝ) (c : ℝ) :
    stochQBellman M γ π (Q + fun _ => c) = stochQBellman M γ π Q + fun _ => γ * c := by
  funext p
  have hrow := sum_row_of_mem_rowStochastic (stateActionKernel_mem hM π) p
  simp only [stochQBellman, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_add]
  rw [show (stateActionKernel M π *ᵥ fun _ => c) p = c by
    simp only [mulVec, dotProduct, ← Finset.sum_mul, hrow, one_mul]]
  ring

/-! ## The sup norm -/

example {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] (Q : S × A → ℝ) :
    ‖Q‖ = Finset.univ.sup' Finset.univ_nonempty fun p => |Q p| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ?_).2 fun p => ?_)
    (Finset.sup'_le _ _ fun p _ => ?_)
  · exact (abs_nonneg _).trans
      (Finset.le_sup' (fun p => |Q p|) (Finset.mem_univ (Classical.arbitrary (S × A))))
  · rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun p => |Q p|) (Finset.mem_univ p)
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm Q p

/-! ## A concrete chain on two states and two actions -/

/-- The uniform policy on two actions. -/
noncomputable def uniform : StochasticPolicy Bool Bool :=
  fun _ => StdSimplex.duple false true (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)

theorem uniform_prob (x a : Bool) : uniform.prob x a = 1 / 2 := by
  cases a <;> simp [uniform, StochasticPolicy.prob, StdSimplex.duple]

/-- Two states and two actions: the action names the next state, and action `true` earns `1`. -/
def chain : MDP Bool Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ a x' := if x' = a then 1 else 0

theorem chain_stochastic : chain.Stochastic :=
  ⟨fun _ _ _ => by simp only [chain]; split_ifs <;> norm_num,
    fun _ a => by cases a <;> simp [chain]⟩

/-- The Q-function equal to `2` at the action `true` and to `0` at the action `false`. -/
def qTrue : Bool × Bool → ℝ := fun p => if p.2 then 2 else 0

example : uniform.expect qTrue true = 1 := by
  simp only [StochasticPolicy.expect, uniform_prob, qTrue, Fintype.sum_bool]
  norm_num

example : (stateActionKernel chain uniform *ᵥ qTrue) (false, true) = 1 ∧
    ∑ x', ∑ a', chain.prob false true x' * uniform.prob x' a' * qTrue (x', a') = 1 := by
  rw [← (stateActionKernel_mulVec_apply chain uniform qTrue false true).1, and_self]
  rw [(stateActionKernel_mulVec_apply chain uniform qTrue false true).2]
  simp only [StochasticPolicy.expect, uniform_prob, qTrue, chain, Fintype.sum_bool]
  norm_num

example : stochQBellman chain (1 / 2) uniform qTrue (false, true) = 3 / 2 := by
  simp only [stochQBellman_apply, qValue, StochasticPolicy.expect, uniform_prob, qTrue, chain,
    Fintype.sum_bool]
  norm_num

example : stateActionKernel chain uniform ∈ rowStochastic ℝ (Bool × Bool) :=
  stateActionKernel_mem chain_stochastic uniform

/-- Transition values `1` for every next state: not a stochastic Markov decision process. -/
def doubled : MDP Bool Bool ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

example : ¬ stateActionKernel doubled uniform ∈ rowStochastic ℝ (Bool × Bool) := by
  intro h
  have hrow := sum_row_of_mem_rowStochastic h (false, false)
  simp only [stateActionKernel, doubled, uniform_prob, Fintype.sum_prod_type,
    Fintype.sum_bool] at hrow
  norm_num at hrow

#print axioms StochasticPolicy.expect
#print axioms stochQBellman
#print axioms stateActionKernel_mulVec_apply
#print axioms stochQBellman_apply

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticQBellmanTest
