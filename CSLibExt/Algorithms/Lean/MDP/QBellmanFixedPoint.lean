/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentDistributionShift
public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The action value is the unique fixed point of the Q-function Bellman operator

For a finite stochastic Markov decision process `M`, a discount `0 ≤ γ < 1` and a stochastic
policy `π`, the action value `Q^π` is the only Q-function fixed by the Bellman operator
`T^π Q = r + γ P^π Q`, and it is the sum of the Neumann series `∑ₜ γ^t (P^π)^t r`: the matrix
`I - γ P^π` on state-action pairs is invertible, and `∑ₜ γ^t (P^π)^t` converges absolutely to its
inverse.

## Main results

* `stochQValue_unique_fixedPoint`: `T^π Q^π = Q^π`; every fixed point of `T^π` is `Q^π`;
  `I - γ P^π` is invertible, `∑ₜ γ^t (P^π)^t` converges absolutely, entry by entry, with sum
  `(I - γ P^π)⁻¹`; and `∑ₜ γ^t (P^π)^t r = Q^π`.

## Implementation notes

The fixed-point statements come from `stochQBellman_eq_self_iff`. For the series, every power of
the row-stochastic matrix `P^π` (`stateActionKernel_mem`) is row-stochastic, so the entries of
`γ^t (P^π)^t` lie in `[0, γ^t]` and the series converges absolutely entry by entry, to some `S`.
Shifting the index gives `γ P^π S = S - I`, so `(I - γ P^π) S = I`; hence `I - γ P^π` is
invertible with inverse `S`. Finally `(I - γ P^π) Q^π = r` by the fixed-point equation, so
`S r = Q^π`.

## References

* R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and efficient off-policy
  reinforcement learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016),
  Section 1, equation (1) and the sentence after it; read in arXiv:1606.02647v2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ}

-- The entries of a power of a row-stochastic matrix lie in `[0, 1]`.
private theorem pow_entry_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (t : ℕ) (p q : ι) : (P ^ t) p q ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (mem_rowStochastic_iff_sum.1 (pow_mem hP t))
  refine ⟨h.1 p q, ?_⟩
  rw [← h.2 p]
  exact single_le_sum (fun r _ => h.1 p r) (mem_univ q)

-- The Neumann series of `γ P` for a row-stochastic `P` and `0 ≤ γ < 1`: its entries are bounded by
-- `γ ^ t`, it converges, and its sum `S` is a right inverse of `1 - γ P`.
private theorem neumann {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ t p q, |(γ ^ t • P ^ t) p q| ≤ γ ^ t) ∧
      ∃ T : Matrix ι ι ℝ, HasSum (fun t : ℕ => γ ^ t • P ^ t) T ∧ (1 - γ • P) * T = 1 := by
  have hbound : ∀ t p q, |(γ ^ t • P ^ t) p q| ≤ γ ^ t := fun t p q => by
    obtain ⟨h0, h1⟩ := pow_entry_mem_Icc hP t p q
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t), abs_of_nonneg h0]
    exact mul_le_of_le_one_right (pow_nonneg hγ0 t) h1
  refine ⟨hbound, ?_⟩
  have hsum : ∀ p q, Summable fun t : ℕ => (γ ^ t • P ^ t) p q := fun p q =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one hγ0 hγ1) fun t => by
      rw [Real.norm_eq_abs]
      exact hbound t p q
  set T : Matrix ι ι ℝ := fun p q => ∑' t : ℕ, (γ ^ t • P ^ t) p q with hT
  have hS : HasSum (fun t : ℕ => γ ^ t • P ^ t) T :=
    Pi.hasSum.2 fun p => Pi.hasSum.2 fun q => (hsum p q).hasSum
  refine ⟨T, hS, ?_⟩
  -- shift the index: `∑ₜ (γ P)^(t+1) = T - 1` and `∑ₜ (γ P) (γ P)^t = (γ P) T`
  have hpow : ∀ t : ℕ, γ ^ t • P ^ t = (γ • P) ^ t := fun t => (smul_pow γ P t).symm
  have h1 : HasSum (fun t : ℕ => (γ • P) ^ (t + 1)) (T - 1) := by
    have := (hasSum_nat_add_iff' 1).2 (by simpa only [hpow] using hS)
    simpa using this
  have h2 : HasSum (fun t : ℕ => (γ • P) ^ (t + 1)) ((γ • P) * T) := by
    have := (show HasSum (fun t : ℕ => (γ • P) ^ t) T by simpa only [hpow] using hS).mul_left
      (γ • P)
    simpa only [pow_succ'] using this
  have heq : (γ • P) * T = T - 1 := h2.unique h1
  rw [sub_mul, one_mul, heq, sub_sub_cancel]

/-- **The action value is the unique fixed point of the Q-function Bellman operator.** Let `M` be
a Markov decision process with finitely many states `S` and actions `A`, real rewards `r(x, a)`
and transition probabilities `P(x' | x, a)` that are nonnegative and sum to `1` over `x'`, let
`0 ≤ γ < 1`, and let `π` be a stochastic policy, with action value
`Q^π(x, a) = r(x, a) + γ ∑ₓ' P(x' | x, a) V^π(x')`, where `V^π` is the value of `π`. Let `P^π` be
the matrix on state-action pairs with entries `P^π((x, a), (x', a')) = P(x' | x, a) π(a' | x')`
and `T^π Q = r + γ P^π Q` the Bellman operator on Q-functions `Q : S × A → ℝ`. Then:
1. `T^π Q^π = Q^π`;
2. every Q-function `Q` with `T^π Q = Q` equals `Q^π`;
3. the matrix `I - γ P^π` is invertible, the series `∑_{t ≥ 0} γ^t (P^π)^t` converges absolutely,
   entry by entry, with sum `(I - γ P^π)⁻¹`, and `Q^π = ∑_{t ≥ 0} γ^t (P^π)^t r`.

Source: Munos, Stepleton, Harutyunyan and Bellemare (Advances in Neural Information Processing
Systems 29, NIPS 2016; read in arXiv:1606.02647v2), Section 1, equation (1), which defines `Q^π`
as `∑_{t ≥ 0} γ^t (P^π)^t r`, and the sentence after it, `T^π Q^π = Q^π = (I - γ P^π)⁻¹ r`;
derived here: the uniqueness of the fixed point, the invertibility of `I - γ P^π` and the
absolute convergence of the series. -/
theorem stochQValue_unique_fixedPoint (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) :
    stochQBellman M γ π (Function.uncurry (stochQValue hM hγ0 hγ1 π)) =
        Function.uncurry (stochQValue hM hγ0 hγ1 π) ∧
      (∀ Q : S × A → ℝ, stochQBellman M γ π Q = Q →
        Q = Function.uncurry (stochQValue hM hγ0 hγ1 π)) ∧
      IsUnit (1 - γ • stateActionKernel M π) ∧
      (∀ p q : S × A, Summable fun t : ℕ => |(γ ^ t • stateActionKernel M π ^ t) p q|) ∧
      HasSum (fun t : ℕ => γ ^ t • stateActionKernel M π ^ t)
        (1 - γ • stateActionKernel M π)⁻¹ ∧
      HasSum (fun t : ℕ => γ ^ t • (stateActionKernel M π ^ t *ᵥ Function.uncurry M.reward))
        (Function.uncurry (stochQValue hM hγ0 hγ1 π)) := by
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π) with hQπ
  set P := stateActionKernel M π with hP
  have hfix : stochQBellman M γ π Qπ = Qπ := (stochQBellman_eq_self_iff hM hγ0 hγ1 π Qπ).2 rfl
  have hPmem : P ∈ rowStochastic ℝ (S × A) := stateActionKernel_mem hM π
  obtain ⟨hbound, T, hS, hright⟩ := neumann hPmem hγ0 hγ1
  have hleft : T * (1 - γ • P) = 1 := mul_eq_one_comm.1 hright
  have hunit : IsUnit (1 - γ • P) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse hright)
  have hinv : (1 - γ • P)⁻¹ = T := inv_eq_right_inv hright
  -- `(I - γ P^π) Q^π = r`, by the fixed-point equation
  have hlin : (1 - γ • P) *ᵥ Qπ = Function.uncurry M.reward := by
    have h := hfix
    rw [stochQBellman] at h
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    nth_rewrite 1 [← h]
    abel
  have hTr : T *ᵥ Function.uncurry M.reward = Qπ := by
    rw [← hlin, mulVec_mulVec, hleft, one_mulVec]
  refine ⟨hfix, fun Q hQ => (stochQBellman_eq_self_iff hM hγ0 hγ1 π Q).1 hQ, hunit,
    fun p q => Summable.of_nonneg_of_le (fun t => abs_nonneg _) (fun t => hbound t p q)
      (summable_geometric_of_lt_one hγ0 hγ1), hinv ▸ hS, ?_⟩
  -- the series applied to `r`, entry by entry
  rw [← hTr]
  refine Pi.hasSum.2 fun p => ?_
  have hentry : ∀ q, HasSum (fun t : ℕ => (γ ^ t • P ^ t) p q * Function.uncurry M.reward q)
      (T p q * Function.uncurry M.reward q) := fun q =>
    (Pi.hasSum.1 (Pi.hasSum.1 hS p) q).mul_right _
  have := hasSum_sum fun q (_ : q ∈ univ) => hentry q
  simpa only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, mul_sum, mul_assoc]
    using this

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
