/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Behrend translates of infinite sets (Erdős Problem 26)

Erdős Problem 26 (Erdős and Tenenbaum): let `A ⊆ ℕ` be infinite. Must there be `k ≥ 1` such that
almost all integers have a divisor of the form `a + k` with `a ∈ A`?
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedBehrendSequenceErdosProblem26Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #26, https://www.erdosproblems.com/26 (status DISPROVED
(LEAN)). UnsolvedMath record UM-30006687 (`EP-26`), dataset ulamai/UnsolvedMath v1.8.0.

`A` is a set of positive integers (with `0 ∈ A` and `k = 1` the divisor `1` would trivialize the
claim for that `A`); "almost all" means natural density `1` among the positive integers.
formal-conjectures `ErdosProblems/26.lean` states the stronger refutation for sequences with `∑ 1/a
= ∞` (van Doorn); this module states the problem as posed (no code imported).
-/

open Filter Topology

/-- The positive integers having a divisor of the form `a + k` with `a ∈ A`. -/
def shiftedMultiples (A : Set ℕ) (k : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ a ∈ A, a + k ∣ n}

/-- Erdős Problem 26: for every infinite set `A` of positive integers there is `k ≥ 1` such that
almost all integers have a divisor of the form `a + k` with `a ∈ A`, i.e. `shiftedMultiples A k`
has natural density `1`. -/
def existsShiftWithDensityOneMultiples : Prop :=
  ∀ A : Set ℕ, A.Infinite → 0 ∉ A → ∃ k : ℕ, 1 ≤ k ∧
    Tendsto (fun N : ℕ => ((shiftedMultiples A k ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 1)

/-- The set `{2 ^ (i + 2) : i ∈ ℕ} = {4, 8, 16, …}` of powers of two from `4` on. Its reciprocal
sum is `1 / 2`, which keeps the multiples of every shift `A + k` below density `1`
(`ncard_shiftedMultiples_le`). -/
def sparsePowersOfTwo : Set ℕ := Set.range fun i : ℕ => 2 ^ (i + 2)

theorem sparsePowersOfTwo_infinite : sparsePowersOfTwo.Infinite :=
  Set.infinite_range_of_injective fun a b h => by
    simpa using Nat.pow_right_injective (le_refl 2) h

theorem zero_notMem_sparsePowersOfTwo : 0 ∉ sparsePowersOfTwo := by
  rintro ⟨i, hi⟩
  exact absurd hi (by positivity)

private theorem shiftedMultiples_subset (k N : ℕ) :
    shiftedMultiples sparsePowersOfTwo k ∩ Set.Icc 1 N ⊆
      ((Finset.range N).biUnion fun i =>
        (Finset.Ioc 0 N).filter fun x => 2 ^ (i + 2) + k ∣ x : Finset ℕ) := by
  rintro n ⟨⟨hn0, ⟨a, ⟨i, rfl⟩, hdvd⟩⟩, hn1, hnN⟩
  simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_Ioc, Set.mem_Iio]
  have hle : 2 ^ (i + 2) + k ≤ n := Nat.le_of_dvd hn0 hdvd
  have hi : i + 2 < 2 ^ (i + 2) := Nat.lt_two_pow_self
  exact ⟨i, by omega, ⟨hn0, hnN⟩, hdvd⟩

/-- For every shift `k` (including `k = 0`), at most `N / 2` of the integers `1, …, N` have a
divisor `2 ^ (i + 2) + k`: such a divisor `d ≤ N` has at most `N / d ≤ N / 2 ^ (i + 2)` multiples
in `[1, N]`, and `∑ᵢ N / 2 ^ (i + 2) ≤ N / 2`. -/
theorem ncard_shiftedMultiples_le (k N : ℕ) :
    ((shiftedMultiples sparsePowersOfTwo k ∩ Set.Icc 1 N).ncard : ℝ) ≤ N / 2 := by
  have h1 : (shiftedMultiples sparsePowersOfTwo k ∩ Set.Icc 1 N).ncard ≤
      ∑ i ∈ Finset.range N, N / (2 ^ (i + 2) + k) := by
    calc _ ≤ ((Finset.range N).biUnion fun i =>
          (Finset.Ioc 0 N).filter fun x => 2 ^ (i + 2) + k ∣ x : Finset ℕ).card := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (shiftedMultiples_subset k N) (Finset.finite_toSet _)
      _ ≤ ∑ i ∈ Finset.range N, ((Finset.Ioc 0 N).filter fun x => 2 ^ (i + 2) + k ∣ x).card :=
          Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl fun i _ => Nat.Ioc_filter_dvd_card_eq_div _ _
  have h2 : ((∑ i ∈ Finset.range N, N / (2 ^ (i + 2) + k) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range N, (N : ℝ) / 4 * (1 / 2) ^ i := by
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((N / (2 ^ (i + 2) + k) : ℕ) : ℝ) ≤ (N : ℝ) / ((2 ^ (i + 2) + k : ℕ) : ℝ) :=
          Nat.cast_div_le
      _ ≤ (N : ℝ) / (2 ^ (i + 2) : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          push_cast
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ = (N : ℝ) / 4 * (1 / 2) ^ i := by
          have e : (2 : ℝ) ^ (i + 2) = 2 ^ i * 4 := by rw [pow_add]; norm_num
          rw [e, one_div, inv_pow]
          field_simp
  have h3 : ∑ i ∈ Finset.range N, (N : ℝ) / 4 * (1 / 2) ^ i ≤ N / 2 := by
    rw [← Finset.mul_sum]
    have := sum_geometric_two_le N
    have hN : (0 : ℝ) ≤ N / 4 := by positivity
    nlinarith
  exact (Nat.cast_le.2 h1).trans (h2.trans h3)

/--
Resolved false, as `erdosproblems.com/26` lists it: for `A = {2 ^ (i + 2)} = {4, 8, 16, …}`, which
is infinite and does not contain `0`, and every `k ≥ 1`, at most `N / 2` of the integers
`1, …, N` have a divisor `a + k` with `a ∈ A` (`ncard_shiftedMultiples_le`, from the convergent sum
`∑ 1 / (2 ^ (i + 2) + k) ≤ 1 / 2`), so the ratio in the statement stays at most `1 / 2` and cannot
tend to `1`. Not proved here: the Davenport-Erdős theorem (a set whose multiples have density `1`
has a divergent reciprocal sum), of which this is only the special case for one set, and Ruzsa's
explicit counterexample; neither is formalized and neither is used. Source: T. F. Bloom, Erdős
Problems, Problem #26, https://www.erdosproblems.com/26 (status DISPROVED (LEAN)); resolution:
H. Davenport and P. Erdős, On sequences of positive integers, J. Indian Math. Soc. (N.S.) (1951),
19-24, erdosproblems.com/26: every Behrend sequence B (almost all integers have a divisor in B) has
∑_{b∈B} 1/b = ∞ [DaEr51], so any infinite A with ∑ 1/a < ∞ is a counterexample; Ruzsa's explicit
counterexample is also recorded there, https://www.erdosproblems.com/26.
-/
theorem existsShiftWithDensityOneMultiples_refuted : ¬ existsShiftWithDensityOneMultiples := by
  intro h
  obtain ⟨k, hk, ht⟩ := h _ sparsePowersOfTwo_infinite zero_notMem_sparsePowersOfTwo
  have h1 : (1 : ℝ) ≤ 1 / 2 := by
    refine le_of_tendsto ht (Eventually.of_forall fun N => ?_)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [div_le_iff₀ (by exact_mod_cast hN)]
      linarith [ncard_shiftedMultiples_le k N]
  norm_num at h1

end MathlibExt.NumberTheory.ShiftedBehrendSequenceErdosProblem26Wanted
