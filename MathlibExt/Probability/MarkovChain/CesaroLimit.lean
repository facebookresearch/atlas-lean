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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Cesàro means of the powers of a finite stochastic matrix

Let `P` be a row-stochastic matrix on a finite state space `S`
(`P ∈ Matrix.rowStochastic ℝ S`) and suppose that `π` is its only stationary distribution. Then
the Cesàro means `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k` of the powers of `P` converge, as
`n → ∞`, to the matrix all of whose rows are `π`, with no aperiodicity assumption. Hence for every
real vector `v₀` with `∑ i, v₀ i = 1` the averages `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v₀ ᵥ* P ^ k`
converge to `π`. For a probability vector `v₀` these averages are the mean distributions of the
first `n` steps of the chain started from `v₀`.

The proof is the compactness argument of
`MathlibExt.Probability.AbelResolvent.tendsto_smul_inv_one_sub_smul_nhdsGT_zero`, the Abel
version: each cluster point `L` of the Cesàro means is row-stochastic and satisfies `L * P = L`,
since `C * P - C = (n : ℝ)⁻¹ • (P ^ n - 1)` for the Cesàro mean `C` of the first `n` powers, so
each row of `L` is a stationary distribution, hence `π`.

## Main results

* `tendsto_inv_smul_sum_range_pow`: if `π` is the only stationary distribution of the
  row-stochastic matrix `P`, the Cesàro means of the powers of `P` tend to the matrix with rows
  `π`.
* `tendsto_inv_smul_sum_range_vecMul_pow`: under the same hypotheses, for every real vector `v₀`
  with `∑ i, v₀ i = 1`, the Cesàro means of `v₀ ᵥ* P ^ k` tend to `π`.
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

Source: derived here, by the compactness argument of
`MathlibExt.Probability.AbelResolvent.tendsto_smul_inv_one_sub_smul_nhdsGT_zero`: each cluster
point `L` of the Cesàro means is row-stochastic and satisfies `L * P = L`, as
`C * P - C = (n : ℝ)⁻¹ • (P ^ n - 1)` for the Cesàro mean `C` of the first `n` powers, so each row
of `L` is a stationary distribution. -/
theorem tendsto_inv_smul_sum_range_pow (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* P = w → w = π) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k) atTop
      (𝓝 (of fun _ j => π j)) := by
  set C : ℕ → Matrix S S ℝ := fun n => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k with hC
  have hmem : ∀ n, 0 < n → C n ∈ rowStochastic ℝ S := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [hC, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ => nonneg_of_mem_rowStochastic (pow_mem hP k))
    · simp only [hC, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [sum_row_of_mem_rowStochastic (pow_mem hP _), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hn'
  have hev : ∀ᶠ n in atTop, C n ∈ rowStochastic ℝ S :=
    eventually_atTop.2 ⟨1, fun n hn => hmem n hn⟩
  refine isCompact_rowStochastic.tendsto_nhds_of_unique_mapClusterPt hev fun L hL hcl => ?_
  -- `C n * P - C n = n⁻¹ • (P ^ n - 1)`, which tends to `0`.
  have htel : ∀ n, C n * P - C n = (n : ℝ)⁻¹ • (P ^ n - 1) := by
    intro n
    simp only [hC, smul_mul_assoc, Finset.sum_mul, ← pow_succ, ← smul_sub]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => P ^ k), pow_zero]
  have hg : Tendsto (fun n => C n * P - C n) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine squeeze_zero_norm (a := fun n : ℕ => (n : ℝ)⁻¹) (fun n => ?_)
      tendsto_inv_atTop_nhds_zero_nat
    rw [htel, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity)]
    have h0 := nonneg_of_mem_rowStochastic (pow_mem hP n) (i := i) (j := j)
    have h1 := le_one_of_mem_rowStochastic (pow_mem hP n) (i := i) (j := j)
    have habs : |(P ^ n) i j - (1 : Matrix S S ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    calc (n : ℝ)⁻¹ * |(P ^ n) i j - (1 : Matrix S S ℝ) i j| ≤ (n : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (n : ℝ)⁻¹ := mul_one _
  have hcont : Continuous fun M : Matrix S S ℝ => M * P - M :=
    (continuous_id.matrix_mul continuous_const).sub continuous_id
  have hLP : L * P - L = 0 := by
    have hc : ClusterPt (L * P - L) (𝓝 0) :=
      (hcl.continuousAt_comp (f := fun M : Matrix S S ℝ => M * P - M)
        hcont.continuousAt).clusterPt.mono hg
    by_contra hne
    exact hc.ne (disjoint_iff.1 (disjoint_nhds_nhds.2 hne))
  have hrow : ∀ i, L i = π := by
    intro i
    refine huniq (L i) (fun j => nonneg_of_mem_rowStochastic hL)
      (sum_row_of_mem_rowStochastic hL i) ?_
    ext j
    simpa [vecMul, dotProduct, Matrix.mul_apply] using
      congrFun (congrFun (sub_eq_zero.1 hLP) i) j
  ext i j
  simp [hrow i]

/-- **Cesàro limit of the distributions of a finite Markov chain with a unique stationary
distribution.** Let `P` be a row-stochastic matrix on a finite state space `S` whose only
stationary distribution is `π`: every `w : S → ℝ` with `w ≥ 0`, `∑ i, w i = 1` and
`w ᵥ* P = w` equals `π`. Then for every real vector `v₀` with `∑ i, v₀ i = 1` the Cesàro means
`(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v₀ ᵥ* P ^ k` tend to `π` as `n → ∞`; `v₀` need not be
nonnegative. When `v₀` is a probability vector, `v₀ ᵥ* P ^ k` is the distribution of the chain
started from `v₀` after `k` steps.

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

end MathlibExt.Probability.CesaroLimit
