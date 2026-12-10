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
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds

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

The fixed-point statements come from `stochQBellman_eq_self_iff`. For the series, the matrix
`γ P^π` has nonnegative entries and every row sum equal to `γ`, as `P^π` is row-stochastic
(`stateActionKernel_mem`), so its spectral radius is at most `γ < 1`
(`Matrix.spectralRadius_le_ofReal_sup'_rowSum`); hence `I - γ P^π` is invertible
(`Matrix.isUnit_one_sub_of_spectralRadius_lt_one`) and `∑ₜ (γ P^π)^t` converges to its inverse
(`Matrix.hasSum_pow_of_spectralRadius_lt_one`). The entries of every term are nonnegative, so the
series converges absolutely entry by entry. Finally `(I - γ P^π) Q^π = r` by the fixed-point
equation, so `(I - γ P^π)⁻¹ r = Q^π`.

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

-- The Neumann series of `γ P` for a row-stochastic `P` and `0 ≤ γ < 1`: the spectral radius of
-- `γ P` is at most its largest row sum `γ`, so `1 - γ P` is invertible and `∑ₜ γ^t P^t` converges
-- to its inverse.
private theorem neumann {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsUnit (1 - γ • P) ∧ HasSum (fun t : ℕ => γ ^ t • P ^ t) (1 - γ • P)⁻¹ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨isUnit_of_subsingleton _, ?_⟩
    rw [Subsingleton.elim (1 - γ • P)⁻¹ 0,
      show (fun t : ℕ => γ ^ t • P ^ t) = fun _ => 0 from Subsingleton.elim _ _]
    exact hasSum_zero
  have hK0 : ∀ i j, 0 ≤ (γ • P) i j := fun i j =>
    mul_nonneg hγ0 (nonneg_of_mem_rowStochastic hP)
  have hρ : spectralRadius ℂ ((γ • P).map (algebraMap ℝ ℂ)) < 1 := by
    refine (spectralRadius_le_ofReal_sup'_rowSum hK0).trans_lt ?_
    have hrow : ∀ i, ∑ j, (γ • P) i j = γ := fun i => by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        sum_row_of_mem_rowStochastic hP, mul_one]
    simp only [hrow, Finset.sup'_const]
    exact ENNReal.ofReal_lt_one.2 hγ1
  refine ⟨isUnit_one_sub_of_spectralRadius_lt_one hρ, ?_⟩
  simpa only [smul_pow] using hasSum_pow_of_spectralRadius_lt_one hρ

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
as `∑_{t ≥ 0} γ^t (P^π)^t r`, and the sentence after it, `T^π Q^π = Q^π = (I - γ P^π)⁻¹ r`
(items 1 and 3); Theorem 1 (Section 3.1), whose operator `R` of equation (3) with all traces
`c_s = 0` is `T^π`, for the uniqueness of the fixed point (item 2); derived here: the
invertibility of `I - γ P^π` and the absolute convergence of the series. -/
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
  obtain ⟨hunit, hS⟩ := neumann hPmem hγ0 hγ1
  have hdet := (isUnit_iff_isUnit_det _).1 hunit
  -- `(I - γ P^π) Q^π = r`, by the fixed-point equation
  have hlin : (1 - γ • P) *ᵥ Qπ = Function.uncurry M.reward := by
    have h := hfix
    rw [stochQBellman] at h
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    nth_rewrite 1 [← h]
    abel
  have hTr : (1 - γ • P)⁻¹ *ᵥ Function.uncurry M.reward = Qπ := by
    rw [← hlin, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  refine ⟨hfix, fun Q hQ => (stochQBellman_eq_self_iff hM hγ0 hγ1 π Q).1 hQ, hunit,
    fun p q => (Pi.hasSum.1 (Pi.hasSum.1 hS p) q).summable.congr fun t => (abs_of_nonneg (by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (pow_nonneg hγ0 t) (nonneg_of_mem_rowStochastic (pow_mem hPmem t)))).symm,
    hS, ?_⟩
  -- the series applied to `r`, entry by entry
  rw [← hTr]
  refine Pi.hasSum.2 fun p => ?_
  have hentry : ∀ q, HasSum (fun t : ℕ => (γ ^ t • P ^ t) p q * Function.uncurry M.reward q)
      ((1 - γ • P)⁻¹ p q * Function.uncurry M.reward q) := fun q =>
    (Pi.hasSum.1 (Pi.hasSum.1 hS p) q).mul_right _
  have := hasSum_sum fun q (_ : q ∈ univ) => hentry q
  simpa only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, mul_sum, mul_assoc]
    using this

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
