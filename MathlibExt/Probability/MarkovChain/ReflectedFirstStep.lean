/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination

/-!
# First-step equations of a walk reflected at zero

Let `p` be real with `1 / 2 < p` and let `c : ℕ → ℝ` be summable. This file solves the linear
equations

`m 0 = c 0 + m 1`,  `m (k + 1) = c (k + 1) + p * m (k + 2) + (1 - p) * m k` for every `k`,

with the boundary condition `m k → 0` as `k → ∞`: they have such a solution, and every such
solution has `m 0 = (c 0 + ∑_{k ≥ 1} c k / p) * (p / (2 p - 1))`. For `p ≤ 1` they have the shape
of the first-step equations of the walk on `ℕ` that moves up surely from `0` and, from `k ≥ 1`, up
with probability `p` and down with probability `1 - p`, collecting the reward `c k` at each visit
to `k`; the statements here are about the equations, not about a stochastic process.

The proof follows Bozic, Gerold and Nowak, who write these equations, with the states shifted by
one, for the expected number of passenger mutations of a tumour that grows from one cell: the
differences `D k = m k - m (k + 1)` satisfy `D 0 = c 0` and `D (k + 1) = c (k + 1) / p + r D k`
with `r = (1 - p) / p`, so `D` is the Cauchy product of `k ↦ r ^ k` with
`c 0, c 1 / p, c 2 / p, …`, whose sum is `m 0` as the partial sums of `D` telescope.

## Main results

* `ProbabilityTheory.reflectedFirstStep_eq`: every solution tending to `0` has
  `m 0 = (c 0 + ∑' k, c (k + 1) / p) * (p / (2 * p - 1))`.
* `ProbabilityTheory.exists_reflectedFirstStep`: a solution tending to `0` exists.

## References

* I. Bozic, J. M. Gerold, M. A. Nowak, *Quantifying clonal and subclonal passenger mutations in
  cancer evolution*, PLoS Comput. Biol. 12 (2016), e1004731,
  <https://doi.org/10.1371/journal.pcbi.1004731>, Methods, Eqs. (40)–(43).
-/

@[expose] public section

open Filter Topology Finset

namespace ProbabilityTheory

variable {p : ℝ} {c : ℕ → ℝ}

-- The rewards divided by `p` from the state `1` on: `e 0 = c 0` and `e (k + 1) = c (k + 1) / p`.
private noncomputable def scaledReward (p : ℝ) (c : ℕ → ℝ) : ℕ → ℝ :=
  Function.update (fun k ↦ c k / p) 0 (c 0)

private lemma scaledReward_zero : scaledReward p c 0 = c 0 := by
  simp [scaledReward]

private lemma scaledReward_succ (k : ℕ) : scaledReward p c (k + 1) = c (k + 1) / p := by
  simp [scaledReward]

private lemma summable_abs_scaledReward (hc : Summable c) :
    Summable fun k ↦ ‖scaledReward p c k‖ := by
  simp only [Real.norm_eq_abs]
  exact ((hc.div_const p).update 0 (c 0)).abs

-- `r = (1 - p) / p` has absolute value below one when `1 / 2 < p`.
private lemma abs_ratio_lt_one (hp : 1 / 2 < p) : |(1 - p) / p| < 1 := by
  have hp0 : 0 < p := by linarith
  rw [abs_lt, lt_div_iff₀ hp0, div_lt_one hp0]
  constructor <;> linarith

private lemma summable_abs_ratio_pow (hp : 1 / 2 < p) :
    Summable fun k ↦ ‖((1 - p) / p) ^ k‖ := by
  simpa only [norm_pow, Real.norm_eq_abs] using
    summable_geometric_of_lt_one (abs_nonneg _) (abs_ratio_lt_one hp)

-- The Cauchy product `D n = ∑_{i ≤ n} e i r ^ (n - i)`.
private noncomputable def cauchyDiff (p : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), scaledReward p c i * ((1 - p) / p) ^ (n - i)

private lemma cauchyDiff_zero : cauchyDiff p c 0 = c 0 := by
  simp [cauchyDiff, scaledReward_zero]

private lemma cauchyDiff_succ (n : ℕ) :
    cauchyDiff p c (n + 1) = c (n + 1) / p + (1 - p) / p * cauchyDiff p c n := by
  rw [cauchyDiff, sum_range_succ, Nat.sub_self, pow_zero, mul_one, scaledReward_succ, add_comm,
    cauchyDiff, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hi)), pow_succ]
  ring

private lemma hasSum_cauchyDiff (hp : 1 / 2 < p) (hc : Summable c) :
    HasSum (cauchyDiff p c) ((c 0 + ∑' k, c (k + 1) / p) * (p / (2 * p - 1))) := by
  have hp0 : 0 < p := by linarith
  have h := hasSum_sum_range_mul_of_summable_norm (summable_abs_scaledReward (p := p) hc)
    (summable_abs_ratio_pow hp)
  have he : ∑' k, scaledReward p c k = c 0 + ∑' k, c (k + 1) / p := by
    rw [((summable_abs_scaledReward hc).of_norm).tsum_eq_zero_add, scaledReward_zero]
    simp only [scaledReward_succ]
  have hr : ∑' k : ℕ, ((1 - p) / p) ^ k = p / (2 * p - 1) := by
    rw [tsum_geometric_of_abs_lt_one (abs_ratio_lt_one hp)]
    field_simp
    ring
  rw [he, hr] at h
  exact h

/-- **First-step equations of a walk reflected at `0`.** Let `p` be real with `1 / 2 < p` and let
`c : ℕ → ℝ` be summable. If `m : ℕ → ℝ` satisfies `m 0 = c 0 + m 1`,
`m (k + 1) = c (k + 1) + p * m (k + 2) + (1 - p) * m k` for every natural `k`, and `m k → 0` as
`k → ∞`, then `m 0 = (c 0 + ∑_{k ≥ 1} c k / p) * (p / (2 p - 1))`. This is the way Bozic, Gerold
and Nowak solve their Eqs. (40)–(41), with the states shifted by one, to obtain their Eq. (43). -/
theorem reflectedFirstStep_eq (hp : 1 / 2 < p) (hc : Summable c) {m : ℕ → ℝ}
    (h0 : m 0 = c 0 + m 1) (hk : ∀ k, m (k + 1) = c (k + 1) + p * m (k + 2) + (1 - p) * m k)
    (hm : Tendsto m atTop (𝓝 0)) :
    m 0 = (c 0 + ∑' k, c (k + 1) / p) * (p / (2 * p - 1)) := by
  have hp0 : 0 < p := by linarith
  -- The differences of `m` are the Cauchy product.
  have hD (n : ℕ) : m n - m (n + 1) = cauchyDiff p c n := by
    induction n with
    | zero => rw [cauchyDiff_zero, h0]; ring
    | succ n ih =>
      rw [cauchyDiff_succ, ← ih]
      have := hk n
      field_simp
      linarith
  -- Their partial sums telescope to `m 0 - m n`.
  have hpart (n : ℕ) : ∑ i ∈ range n, cauchyDiff p c i = m 0 - m n := by
    rw [← sum_congr rfl fun i _ ↦ hD i, ← neg_sub, ← sum_range_sub m n]
    simp
  have hlim : Tendsto (fun n ↦ ∑ i ∈ range n, cauchyDiff p c i) atTop (𝓝 (m 0)) := by
    simpa [hpart] using (tendsto_const_nhds (x := m 0)).sub hm
  exact tendsto_nhds_unique hlim (hasSum_cauchyDiff hp hc).tendsto_sum_nat

/-- **Solutions of the first-step equations.** Let `p` be real with `1 / 2 < p` and let
`c : ℕ → ℝ` be summable. Some `m : ℕ → ℝ` satisfies `m 0 = c 0 + m 1`,
`m (k + 1) = c (k + 1) + p * m (k + 2) + (1 - p) * m k` for every natural `k`, and `m k → 0` as
`k → ∞`. -/
theorem exists_reflectedFirstStep (hp : 1 / 2 < p) (hc : Summable c) :
    ∃ m : ℕ → ℝ, m 0 = c 0 + m 1 ∧
      (∀ k, m (k + 1) = c (k + 1) + p * m (k + 2) + (1 - p) * m k) ∧
      Tendsto m atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hs := (hasSum_cauchyDiff hp hc).summable
  -- The tails of the Cauchy product.
  let m : ℕ → ℝ := fun n ↦ ∑' k, cauchyDiff p c (k + n)
  have hstep (n : ℕ) : m n = cauchyDiff p c n + m (n + 1) := by
    simp only [m]
    rw [((summable_nat_add_iff n).mpr hs).tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    exact tsum_congr fun k ↦ congrArg _ (by omega)
  refine ⟨m, ?_, fun k ↦ ?_, tendsto_sum_nat_add _⟩
  · rw [hstep 0, cauchyDiff_zero]
  · have h1 := hstep k
    have h2 := hstep (k + 1)
    rw [cauchyDiff_succ, show k + 1 + 1 = k + 2 from rfl] at h2
    have h2' : p * m (k + 1) = c (k + 1) + (1 - p) * cauchyDiff p c k + p * m (k + 2) := by
      rw [h2]
      field_simp
    linear_combination (p - 1) * h1 + h2'

end ProbabilityTheory
