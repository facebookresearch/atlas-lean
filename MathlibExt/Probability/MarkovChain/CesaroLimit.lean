/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Real

import MathlibExt.Probability.MarkovChain.AbelResolvent
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cesàro means of the powers of a finite stochastic matrix

Let `P` be a row-stochastic matrix on a finite state space `S`
(`P ∈ Matrix.rowStochastic ℝ S`) and suppose that `π` is its only stationary distribution. Then
the Cesàro means `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k` of the powers of `P` converge, as
`n → ∞`, to the matrix all of whose rows are `π`, with no aperiodicity assumption. Hence for every
real vector `v₀` with `∑ i, v₀ i = 1` the averages `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v₀ ᵥ* P ^ k`
converge to `π`, and for every real vector `u` the averages of `u ⬝ᵥ (v₀ ᵥ* P ^ k)` converge to
`u ⬝ᵥ π`. For a probability vector `v₀`, `v₀ ᵥ* P ^ k` is the distribution after `k` steps of the
chain started from `v₀`, and `u ⬝ᵥ (v₀ ᵥ* P ^ k)` the expected value of `u` at that step.

The proof is that of the Abel version,
`MathlibExt.Probability.AbelResolvent.tendsto_smul_inv_one_sub_smul_nhdsGT_zero`: both apply
`MathlibExt.Probability.AbelResolvent.tendsto_of_tendsto_mul_sub`, here to the Cesàro means `C`,
which are row-stochastic and satisfy `C * P - C = (n : ℝ)⁻¹ • (P ^ n - 1)`.

## Main results

* `tendsto_inv_smul_sum_range_pow`: if `π` is the only stationary distribution of the
  row-stochastic matrix `P`, the Cesàro means of the powers of `P` tend to the matrix with rows
  `π`.
* `tendsto_inv_smul_sum_range_vecMul_pow`: under the same hypotheses, for every real vector `v₀`
  with `∑ i, v₀ i = 1`, the Cesàro means of `v₀ ᵥ* P ^ k` tend to `π`.
* `tendsto_inv_mul_sum_range_dotProduct_vecMul_pow`: under the same hypotheses, for every real
  vector `u`, the Cesàro means of `u ⬝ᵥ (v₀ ᵥ* P ^ k)` tend to `u ⬝ᵥ π`.
-/

@[expose] public section

open Filter Matrix Topology

namespace MathlibExt.Probability.CesaroLimit

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- **Cesàro limit of the powers of a stochastic matrix with a unique stationary distribution.**
Let `P` be a row-stochastic matrix on a finite state space `S` and suppose that `π` is its only
stationary distribution: every `w : S → ℝ` with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals
`π`. Then the Cesàro means `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k` tend, as `n → ∞`, to the
matrix all of whose rows are `π`. No aperiodicity is assumed.

Source: derived here, from `MathlibExt.Probability.AbelResolvent.tendsto_of_tendsto_mul_sub`: for
`n ≥ 1` the Cesàro mean `C` of the first `n` powers is row-stochastic, as a convex combination of
the row-stochastic matrices `P ^ k`, and `C * P - C = (n : ℝ)⁻¹ • (P ^ n - 1)` tends to `0`. -/
theorem tendsto_inv_smul_sum_range_pow (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* P = w → w = π) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k) atTop
      (𝓝 (of fun _ j => π j)) := by
  have hmem : ∀ n : ℕ, 0 < n → (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k ∈ rowStochastic ℝ S := by
    intro n hn
    rw [Finset.smul_sum]
    refine convex_rowStochastic.sum_mem (fun _ _ => by positivity) ?_ fun k _ => pow_mem hP k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')
  refine AbelResolvent.tendsto_of_tendsto_mul_sub huniq
    (eventually_atTop.2 ⟨1, fun n hn => hmem n hn⟩) ?_
  refine AbelResolvent.tendsto_sub_of_eq_smul (H := fun n => P ^ n) (c := fun n : ℕ => (n : ℝ)⁻¹)
    tendsto_inv_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => ⟨by positivity, pow_mem hP n, ?_⟩)
  simp only [smul_mul_assoc, Finset.sum_mul, ← pow_succ, ← smul_sub]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => P ^ k), pow_zero]

/-- **Cesàro limit of the distributions of a finite Markov chain.** Let `P` be a row-stochastic
matrix on a finite state space `S` whose only stationary distribution is `π`: every `w : S → ℝ`
with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Then for every real vector `v₀` with
`∑ i, v₀ i = 1` the Cesàro means `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v₀ ᵥ* P ^ k` tend to `π` as
`n → ∞`; `v₀` need not be nonnegative. When `v₀` is a probability vector, `v₀ ᵥ* P ^ k` is the
distribution after `k` steps of the chain started from `v₀`.

Source: derived here, from `tendsto_inv_smul_sum_range_pow`, since
`v₀ ᵥ* L = (∑ i, v₀ i) • π = π` for the matrix `L` all of whose rows are `π`. -/
theorem tendsto_inv_smul_sum_range_vecMul_pow (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* P = w → w = π)
    {v₀ : S → ℝ} (hv₀ : ∑ i, v₀ i = 1) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v₀ ᵥ* P ^ k) atTop (𝓝 π) := by
  have h := ((continuous_const (y := v₀)).matrix_vecMul continuous_id).continuousAt.tendsto.comp
    (tendsto_inv_smul_sum_range_pow hP huniq)
  have hlim : v₀ ᵥ* (of fun _ j => π j : Matrix S S ℝ) = π := by
    ext j
    simp [vecMul, dotProduct, ← Finset.sum_mul, hv₀]
  simp only [id_eq] at h
  rw [hlim] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, vecMul_smul, vecMul_sum]

/-- **Cesàro limit of expected values along a finite Markov chain.** Let `P` be a row-stochastic
matrix on a finite state space `S` whose only stationary distribution is `π`: every `w : S → ℝ`
with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Then for every real vector `v₀` with
`∑ i, v₀ i = 1` and every real vector `u`, the Cesàro means
`(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u ⬝ᵥ (v₀ ᵥ* P ^ k)` tend to `u ⬝ᵥ π` as `n → ∞`. When `v₀` is a
probability vector, `u ⬝ᵥ (v₀ ᵥ* P ^ k)` is the expected value of `u` after `k` steps of the chain
started from `v₀`, so the long-run average of these expectations is `u ⬝ᵥ π`.

Source: derived here, from `tendsto_inv_smul_sum_range_vecMul_pow`, as `w ↦ u ⬝ᵥ w` is continuous
and linear. -/
theorem tendsto_inv_mul_sum_range_dotProduct_vecMul_pow (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* P = w → w = π)
    {v₀ : S → ℝ} (hv₀ : ∑ i, v₀ i = 1) (u : S → ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u ⬝ᵥ (v₀ ᵥ* P ^ k)) atTop
      (𝓝 (u ⬝ᵥ π)) := by
  have h := ((continuous_const (y := u)).dotProduct continuous_id).continuousAt.tendsto.comp
    (tendsto_inv_smul_sum_range_vecMul_pow hP huniq hv₀)
  refine h.congr fun n => ?_
  simp [dotProduct_smul, dotProduct_sum]

end MathlibExt.Probability.CesaroLimit
