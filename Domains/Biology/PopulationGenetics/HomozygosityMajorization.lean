/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Analysis.Convex.GreedyMajorization

/-!
# Majorization bounds on homozygosity given the most frequent allele

A frequency vector is a sequence `p : ℕ → ℝ`, `p i` being the frequency of the `(i + 1)`-th most
frequent allele at a locus: nonnegative, antitone, with finitely many nonzero terms and
`∑ᶠ i, p i = 1`. A frequency vector with at most `I` alleles is one with `p i = 0` for `i ≥ I`.
The largest frequency is `M = p 0`, which lies in `(0, 1]`. Write `⌊x⌋`, `⌈x⌉` and
`{x} = x - ⌊x⌋` for the floor, the ceiling and the fractional part.

For `f` convex on `[0, ∞)` with `f 0 = 0` and `f ≥ 0` on `[0, 1]`, the sum
`F(p) = ∑ᶠ i, f (p i)` satisfies `f(M) ≤ F(p) ≤ ⌊1/M⌋ * f(M) + f({1/M} * M)`, and with at most
`I ≥ 2` alleles also `f(M) + (I - 1) * f((1 - M) / (I - 1)) ≤ F(p)`. For any `f` with
`f 0 = 0`, the upper bound is the value of `F` at the greedy vector
`(M, …, M, 1 - (⌈1/M⌉ - 1) * M, 0, …)`, with `⌈1/M⌉ - 1` entries `M`, for every `M ∈ (0, 1]`;
and the lower bound with `I ≥ 2` alleles is its value at
`(M, (1 - M) / (I - 1), …, (1 - M) / (I - 1))`, of length `I`, for every `M ∈ [1/I, 1]`. Both
vectors are frequency vectors with largest entry `M`.

For the `α`-homozygosity `J_α(p) = ∑ᶠ i, p i ^ α` with `α > 1`,
`M ^ α ≤ J_α(p) ≤ ⌊1/M⌋ * M ^ α + ({1/M} * M) ^ α`, with equality on the right exactly when
`p = (M, …, M, 1 - ⌊1/M⌋ * M, 0, …)`, with `⌊1/M⌋` entries `M`, and on the left exactly when
`M = 1`. For `M ∈ (0, 1]` and `K = ⌈1/M⌉`, the upper bound for `α = 2` is
`1 - M * (K - 1) * (2 - K * M)`; and with at most `I ≥ 2` alleles the homozygosity
`J = ∑ᶠ i, p i ^ 2` satisfies `J ≥ (I * M ^ 2 - 2 * M + 1) / (I - 1)`, with equality exactly
when `p i = (1 - M) / (I - 1)` for `1 ≤ i < I`.

The upper bound is `ConvexOn.sum_le_mul_add_of_sum_eq` with `q = ⌊1/M⌋` and
`r = {1/M} * M = 1 - ⌊1/M⌋ * M`, and its equality case for `J_α` is
`StrictConvexOn.sum_eq_mul_add_iff_of_sum_eq` for the strictly convex `x ↦ x ^ α`, together
with the order of the frequencies. The lower bound with `I` alleles is Jensen's inequality for
the `I - 1` frequencies after the largest; for `α = 2` its excess is
`∑_{1 ≤ i < I} (p i - (1 - M) / (I - 1)) ^ 2`.

## Main result

* `majorization_bounds_of_most_frequent_allele`

## References

* A. J. Aw, N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
  majorization*, J. Math. Biol. 77 (2018), 711–737, Theorems 3.1, 3.2, 3.8 and 3.9 and
  Corollary 3.5, <https://doi.org/10.1007/s00285-018-1226-x>.
-/

public section

open Finset

namespace Domains.Biology.PopulationGenetics.HomozygosityMajorization

/-- A sum over a sequence that vanishes from `N` on, of a function that vanishes at `0`, is
its sum over `range N`. -/
private theorem finsum_comp_eq_sum_range {p : ℕ → ℝ} {N : ℕ} (hN : ∀ i, N ≤ i → p i = 0)
    (g : ℝ → ℝ) (hg : g 0 = 0) : ∑ᶠ i, g (p i) = ∑ i ∈ range N, g (p i) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (by rw [hN i (not_lt.1 h), hg])

private theorem finsum_eq_sum_range {p : ℕ → ℝ} {N : ℕ} (hN : ∀ i, N ≤ i → p i = 0) :
    ∑ᶠ i, p i = ∑ i ∈ range N, p i :=
  finsum_comp_eq_sum_range hN id rfl

/-- A sequence with finite support vanishes from some index on. -/
private theorem exists_eq_zero_of_le {p : ℕ → ℝ} (hfin : (Function.support p).Finite) :
    ∃ N, ∀ i, N ≤ i → p i = 0 := by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun i hi => ?_⟩
  by_contra h
  have := hB (Function.mem_support.2 h)
  omega

/-- The largest term `p 0` of a nonnegative antitone sequence summing to `1` lies in `(0, 1]`,
and bounds every term. -/
private theorem freq_facts {p : ℕ → ℝ} {N : ℕ} (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p)
    (hsum : ∑ i ∈ range N, p i = 1) :
    0 < p 0 ∧ p 0 ≤ 1 ∧ ∀ i, p i ∈ Set.Icc 0 (p 0) := by
  have hle : ∀ i, p i ≤ p 0 := fun i => hanti (Nat.zero_le i)
  refine ⟨?_, ?_, fun i => ⟨hp i, hle i⟩⟩
  · by_contra h
    have h0 : ∀ i, p i = 0 := fun i => le_antisymm ((hle i).trans (not_lt.1 h)) (hp i)
    simp [h0] at hsum
  · rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · subst hN0; simp at hsum
    · rw [← hsum]
      exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_range.2 hN0)

/-- For `M ∈ (0, 1]`: `⌊1/M⌋` is a positive natural number `q`, and
`{1/M} * M = 1 - q * M` lies in `[0, M)`. -/
private theorem floor_facts {M : ℝ} (hM : 0 < M) (hM1 : M ≤ 1) :
    ((⌊1 / M⌋₊ : ℕ) : ℝ) = (⌊1 / M⌋ : ℝ) ∧ Int.fract (1 / M) * M = 1 - ⌊1 / M⌋₊ * M ∧
      0 ≤ Int.fract (1 / M) * M ∧ Int.fract (1 / M) * M < M ∧ 1 ≤ ⌊1 / M⌋₊ := by
  have h1 : 0 ≤ 1 / M := by positivity
  have hcast : ((⌊1 / M⌋₊ : ℕ) : ℝ) = (⌊1 / M⌋ : ℝ) := natCast_floor_eq_intCast_floor h1
  refine ⟨hcast, ?_, mul_nonneg (Int.fract_nonneg _) hM.le, ?_, ?_⟩
  · rw [← Int.self_sub_floor, ← hcast]
    field_simp
  · calc Int.fract (1 / M) * M < 1 * M := mul_lt_mul_of_pos_right (Int.fract_lt_one _) hM
      _ = M := one_mul M
  · rw [Nat.one_le_floor_iff, le_div_iff₀ hM]; linarith

/-- The upper bound `F(p) ≤ ⌊1/M⌋ * f(M) + f({1/M} * M)`. -/
private theorem upper_bound {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    {p : ℕ → ℝ} {N : ℕ} (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p)
    (hsum : ∑ i ∈ range N, p i = 1) :
    ∑ i ∈ range N, f (p i) ≤ ⌊1 / p 0⌋ * f (p 0) + f (Int.fract (1 / p 0) * p 0) := by
  obtain ⟨hM, hM1, hpM⟩ := freq_facts hp hanti hsum
  obtain ⟨hcast, hfr, hr0, hrM, -⟩ := floor_facts hM hM1
  rw [← hcast]
  refine (hf.subset Set.Icc_subset_Ici_self (convex_Icc 0 (p 0))).sum_le_mul_add_of_sum_eq hf0
    (fun i _ => hpM i) ⟨hr0, hrM.le⟩ ?_
  rw [hsum, hfr]; ring

/-- The lower bound `f(M) ≤ F(p)`. -/
private theorem lower_bound {f : ℝ → ℝ} (hfnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    {p : ℕ → ℝ} {N : ℕ} (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p)
    (hsum : ∑ i ∈ range N, p i = 1) :
    f (p 0) ≤ ∑ i ∈ range N, f (p i) := by
  obtain ⟨hM, hM1, hpM⟩ := freq_facts hp hanti hsum
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0; simp at hsum
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ range n, f (p (i + 1)) :=
    Finset.sum_nonneg fun i _ => hfnn _ ⟨hp _, (hpM _).2.trans hM1⟩
  linarith

/-- The value of `∑ᶠ i, g (p i)` at the greedy vector `p = (M, …, M, r, 0, …)`, with `q`
entries `M`. -/
private theorem finsum_greedy (g : ℝ → ℝ) (hg : g 0 = 0) {q : ℕ} {M r : ℝ} {p : ℕ → ℝ}
    (hp : ∀ i, p i = if i < q then M else if i = q then r else 0) :
    ∑ᶠ i, g (p i) = q * g M + g r := by
  rw [finsum_comp_eq_sum_range (N := q + 1) (fun i hi => by
    rw [hp, ite_eq_right (by omega), ite_eq_right (by omega)]) g hg, Finset.sum_range_succ,
    hp q, ite_eq_right (lt_irrefl q), ite_eq_left rfl,
    Finset.sum_congr rfl fun i hi => by rw [hp, ite_eq_left (Finset.mem_range.1 hi)]]
  simp

/-- The greedy vector `(M, …, M, r, 0, …)` with `0 ≤ r ≤ M` is nonnegative and antitone, and it
vanishes from index `q + 1` on. -/
private theorem greedy_props {q : ℕ} {M r : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ M) {p : ℕ → ℝ}
    (hp : ∀ i, p i = if i < q then M else if i = q then r else 0) :
    (∀ i, 0 ≤ p i) ∧ Antitone p ∧ (∀ i, q + 1 ≤ i → p i = 0) := by
  have hM : 0 ≤ M := hr0.trans hrM
  refine ⟨fun i => ?_, antitone_nat_of_succ_le fun n => ?_, fun i hi => ?_⟩
  · rw [hp]; split_ifs <;> linarith
  · rw [hp, hp]; split_ifs <;> linarith
  · rw [hp, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The greedy vector with `⌈1/M⌉ - 1` entries `M` followed by `1 - (⌈1/M⌉ - 1) * M` is the one
with `⌊1/M⌋` entries `M` followed by `1 - ⌊1/M⌋ * M`: if `1/M` is an integer, both are `1/M`
entries `M`, and otherwise `⌈1/M⌉ = ⌊1/M⌋ + 1`. -/
private theorem greedy_ceil_eq_floor {M : ℝ} (hM : 0 < M) (i : ℕ) :
    (if (i : ℤ) + 1 < ⌈1 / M⌉ then M
      else if (i : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) =
    (if i < ⌊1 / M⌋₊ then M else if i = ⌊1 / M⌋₊ then 1 - ⌊1 / M⌋₊ * M else 0) := by
  have h1 : 0 ≤ 1 / M := by positivity
  have hfl : (⌊1 / M⌋₊ : ℝ) ≤ 1 / M := Nat.floor_le h1
  have hlt : 1 / M < ⌊1 / M⌋₊ + 1 := Nat.lt_floor_add_one _
  set q := ⌊1 / M⌋₊ with hq
  rcases eq_or_lt_of_le hfl with heq | hlt'
  · have hceil : ⌈1 / M⌉ = (q : ℤ) := by rw [← heq, Int.ceil_natCast]
    have hqM : (q : ℝ) * M = 1 := by rw [heq]; field_simp
    rw [hceil]
    split_ifs <;> first | rfl | omega | (push_cast; linarith)
  · have hceil : ⌈1 / M⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [hceil]
    split_ifs <;> first | rfl | omega | (push_cast; ring)

/-- The greedy vector with `⌈1/M⌉ - 1` entries `M` followed by `1 - (⌈1/M⌉ - 1) * M`, for
`M ∈ (0, 1]`, is a frequency vector with largest entry `M`, and `F` takes the value
`⌊1/M⌋ * f(M) + f({1/M} * M)` there. -/
private theorem greedy_attains {f : ℝ → ℝ} (hf0 : f 0 = 0) {M : ℝ} (hM : 0 < M) (hM1 : M ≤ 1)
    {g : ℕ → ℝ} (hg : ∀ i, g i = if (i : ℤ) + 1 < ⌈1 / M⌉ then M
        else if (i : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) :
    (∀ i, 0 ≤ g i) ∧ Antitone g ∧ (Function.support g).Finite ∧ ∑ᶠ i, g i = 1 ∧ g 0 = M ∧
      ∑ᶠ i, f (g i) = ⌊1 / M⌋ * f M + f (Int.fract (1 / M) * M) := by
  obtain ⟨hcast, hfr, hr0, hrM, hq1⟩ := floor_facts hM hM1
  have hg' : ∀ i, g i = if i < ⌊1 / M⌋₊ then M
      else if i = ⌊1 / M⌋₊ then 1 - ⌊1 / M⌋₊ * M else 0 :=
    fun i => (hg i).trans (greedy_ceil_eq_floor hM i)
  rw [hfr] at hr0 hrM
  obtain ⟨hnn, hanti, hvan⟩ := greedy_props hr0 hrM.le hg'
  refine ⟨hnn, hanti, (Set.finite_Iio (⌊1 / M⌋₊ + 1)).subset fun i hi => ?_, ?_, ?_, ?_⟩
  · by_contra h
    exact hi (hvan i (not_lt.1 h))
  · have := finsum_greedy id rfl hg'
    simp only [id] at this
    rw [this]; ring
  · rw [hg', ite_eq_left (by omega)]
  · rw [finsum_greedy f hf0 hg', hfr, hcast]

/-- The vector `(M, (1 - M) / (I - 1), …, (1 - M) / (I - 1))` of length `I ≥ 2`, for
`1/I ≤ M ≤ 1`, is a frequency vector with largest entry `M`, and `F` takes the value
`f(M) + (I - 1) * f((1 - M) / (I - 1))` there. -/
private theorem even_attains {f : ℝ → ℝ} (hf0 : f 0 = 0) {I : ℕ} (hI : 2 ≤ I) {M : ℝ}
    (hIM : 1 / I ≤ M) (hM1 : M ≤ 1) {u : ℕ → ℝ}
    (hu : ∀ i, u i = if i = 0 then M else if i < I then (1 - M) / (I - 1) else 0) :
    (∀ i, 0 ≤ u i) ∧ Antitone u ∧ (∀ i, I ≤ i → u i = 0) ∧ ∑ᶠ i, u i = 1 ∧ u 0 = M ∧
      ∑ᶠ i, f (u i) = f M + (I - 1) * f ((1 - M) / (I - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, I = n + 2 := ⟨I - 2, by omega⟩
  have hn : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  simp only [hn] at hu ⊢
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hIM' : 1 ≤ ((n : ℝ) + 2) * M := by
    have h2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    rw [div_le_iff₀ h2] at hIM
    push_cast at hIM
    linarith
  have hM0 : 0 < M := by nlinarith
  have hm0 : 0 ≤ (1 - M) / (n + 1) := div_nonneg (by linarith) hn0.le
  have hmM : (1 - M) / (n + 1) ≤ M := by
    rw [div_le_iff₀ hn0]; nlinarith
  have hvan : ∀ i, n + 2 ≤ i → u i = 0 := fun i hi => by
    rw [hu, ite_eq_right (by omega), ite_eq_right (by omega)]
  have htail : ∀ g : ℝ → ℝ,
      ∑ i ∈ range (n + 1), g (u (i + 1)) = (n + 1) * g ((1 - M) / (n + 1)) := by
    intro g
    have h : ∀ i ∈ range (n + 1), g (u (i + 1)) = g ((1 - M) / (n + 1)) := by
      intro i hi
      have hi' : i + 1 < n + 2 := by rw [Finset.mem_range] at hi; omega
      rw [hu (i + 1), ite_eq_right (Nat.succ_ne_zero i), ite_eq_left hi']
    rw [Finset.sum_congr rfl h]
    simp
  refine ⟨fun i => ?_, antitone_nat_of_succ_le fun i => ?_, hvan, ?_, ?_, ?_⟩
  · rw [hu]; split_ifs <;> linarith
  · rw [hu, hu]; split_ifs <;> first | contradiction | linarith
  · have h := htail id
    simp only [id] at h
    rw [finsum_eq_sum_range hvan, Finset.sum_range_succ', h, hu 0, ite_eq_left rfl]
    field_simp
    ring
  · rw [hu, ite_eq_left rfl]
  · rw [finsum_comp_eq_sum_range hvan f hf0, Finset.sum_range_succ', htail f, hu 0,
      ite_eq_left rfl]
    ring

/-- Jensen's inequality for the `n + 1` frequencies after the largest:
`f(M) + (n + 1) * f((1 - M) / (n + 1)) ≤ F(p)` for a vector of length `n + 2`. -/
private theorem jensen_lower {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {n : ℕ} {p : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i ∈ range (n + 2), p i = 1) :
    f (p 0) + (n + 1) * f ((1 - p 0) / (n + 1)) ≤ ∑ i ∈ range (n + 2), f (p i) := by
  rw [Finset.sum_range_succ'] at hsum ⊢
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hJ := hf.map_sum_le (t := range (n + 1)) (w := fun _ => 1 / ((n : ℝ) + 1))
    (p := fun i => p (i + 1)) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp)
    (fun i _ => hp (i + 1))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have hs : ∑ i ∈ range (n + 1), p (i + 1) = 1 - p 0 := by linarith
  rw [hs] at hJ
  have h1 : (1 - p 0) / (n + 1) = 1 / (n + 1) * (1 - p 0) := by ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left hJ hn.le
  rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at h2
  linarith

/-- For a vector of length `n + 2` summing to `1`, the homozygosity exceeds
`((n + 2) * M ^ 2 - 2 * M + 1) / (n + 1)` by `∑_{i < n + 1} (p (i + 1) - (1 - M) / (n + 1)) ^ 2`. -/
private theorem sum_sq_eq {n : ℕ} {p : ℕ → ℝ} (hsum : ∑ i ∈ range (n + 2), p i = 1) :
    ∑ i ∈ range (n + 2), p i ^ 2 =
      ((n + 2) * p 0 ^ 2 - 2 * p 0 + 1) / (n + 1) +
        ∑ i ∈ range (n + 1), (p (i + 1) - (1 - p 0) / (n + 1)) ^ 2 := by
  rw [Finset.sum_range_succ'] at hsum ⊢
  have hs : ∑ i ∈ range (n + 1), p (i + 1) = 1 - p 0 := by linarith
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- An antitone nonnegative vector, vanishing from `N` on and with sum `q * p 0 + r` over
`range N`, whose terms below `N` are `0`, `r` or `p 0` with exactly `q` of them equal to
`p 0 > 0`, is the greedy vector `(p 0, …, p 0, r, 0, …)`. -/
private theorem eq_greedy_of_card {p : ℕ → ℝ} {N q : ℕ} {r : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hanti : Antitone p) (hN : ∀ i, N ≤ i → p i = 0) (hsum : ∑ i ∈ range N, p i = q * p 0 + r)
    (hM : 0 < p 0) (hr0 : 0 ≤ r)
    (hval : ∀ i ∈ range N, p i = 0 ∨ p i = r ∨ p i = p 0)
    (hcard : ((range N).filter fun i => p i = p 0).card = q) :
    ∀ i, p i = if i < q then p 0 else if i = q then r else 0 := by
  classical
  have hMi : ∀ i, p i = p 0 → i < N := fun i h => by
    by_contra h'
    rw [hN i (not_lt.1 h')] at h
    exact hM.ne h
  have hdown : ∀ i j, j ≤ i → p i = p 0 → p j = p 0 := fun i j hji h =>
    le_antisymm (hanti (Nat.zero_le j)) (h ▸ hanti hji)
  -- the entries equal to `p 0` are the first `q`
  have hiff : ∀ i, p i = p 0 ↔ i < q := by
    intro i
    constructor
    · intro h
      have hsub : range (i + 1) ⊆ (range N).filter fun j => p j = p 0 := fun j hj => by
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hpj := hdown i j hj' h
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hMi j hpj), hpj⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      omega
    · intro hi
      by_contra h
      have hsub : ((range N).filter fun j => p j = p 0) ⊆ range i := fun j hj => by
        obtain ⟨-, hpj⟩ := Finset.mem_filter.1 hj
        rw [Finset.mem_range]
        by_contra hij
        exact h (hdown j i (not_lt.1 hij) hpj)
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      omega
  have hqN : q ≤ N := hcard ▸ (Finset.card_filter_le _ _).trans (Finset.card_range N).le
  have hrest : ∀ i, q ≤ i → p i = 0 ∨ p i = r := fun i hi => by
    by_cases hiN : i < N
    · rcases hval i (Finset.mem_range.2 hiN) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ((hiff i).1 h) (not_lt.2 hi)
    · exact Or.inl (hN i (not_lt.1 hiN))
  -- the entries from `q` on add up to `r`
  have hIco : ∑ i ∈ Finset.Ico q N, p i = r := by
    have h1 := Finset.sum_range_add_sum_Ico p hqN
    have h2 : ∑ i ∈ range q, p i = q * p 0 := by
      rw [Finset.sum_congr rfl fun i hi => (hiff i).2 (Finset.mem_range.1 hi)]
      simp
    rw [h2, hsum] at h1
    linarith
  intro i
  rcases lt_trichotomy i q with hi | hi | hi
  · rw [ite_eq_left hi]; exact (hiff i).2 hi
  · subst hi
    rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl]
    rcases hrest i le_rfl with h | h
    · -- every later entry then vanishes, so `r = 0`
      have hz : ∑ j ∈ Finset.Ico i N, p j = 0 :=
        Finset.sum_eq_zero fun j hj => le_antisymm
          (h ▸ hanti (Finset.mem_Ico.1 hj).1) (hp j)
      rw [h]; linarith
    · exact h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases hrest i hi.le with h | h
    · exact h
    · rcases hr0.eq_or_lt with hr | hr
      · rw [h, hr]
      · -- a second entry `r` would make the entries from `q` on add up to at least `2 * r`
        exfalso
        have hiN : i < N := by
          by_contra hiN
          rw [hN i (not_lt.1 hiN)] at h
          exact hr.ne h
        have hpq : r ≤ p q := h ▸ hanti hi.le
        have hpair : p q + p i ≤ ∑ j ∈ Finset.Ico q N, p j := by
          rw [← Finset.sum_pair (f := p) (by omega : q ≠ i)]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
              · exact Finset.mem_Ico.2 ⟨hi.le, hiN⟩)
            (fun j _ _ => hp j)
        linarith

/-- Equality in the upper bound for `J_α`, `α > 1`, holds exactly at the greedy vector. -/
private theorem rpow_upper_eq_iff {α : ℝ} (hα : 1 < α) {p : ℕ → ℝ} {N : ℕ} (hp : ∀ i, 0 ≤ p i)
    (hanti : Antitone p) (hN : ∀ i, N ≤ i → p i = 0) (hsum : ∑ i ∈ range N, p i = 1) :
    ∑ i ∈ range N, p i ^ α = ⌊1 / p 0⌋ * p 0 ^ α + (Int.fract (1 / p 0) * p 0) ^ α ↔
      ∀ i, p i = if (i : ℤ) < ⌊1 / p 0⌋ then p 0
        else if (i : ℤ) = ⌊1 / p 0⌋ then 1 - ⌊1 / p 0⌋ * p 0 else 0 := by
  obtain ⟨hM, hM1, hpM⟩ := freq_facts hp hanti hsum
  obtain ⟨hcast, hfr, hr0, hrM, -⟩ := floor_facts hM hM1
  have h1 : 0 ≤ 1 / p 0 := by positivity
  have hqz : ((⌊1 / p 0⌋₊ : ℕ) : ℤ) = ⌊1 / p 0⌋ := Int.natCast_floor_eq_floor h1
  rw [hfr] at hr0 hrM
  have hcond : ∀ i : ℕ, ((i : ℤ) < ⌊1 / p 0⌋ ↔ i < ⌊1 / p 0⌋₊) ∧
      ((i : ℤ) = ⌊1 / p 0⌋ ↔ i = ⌊1 / p 0⌋₊) := fun i => by
    rw [← hqz]; exact ⟨Nat.cast_lt, Nat.cast_inj⟩
  simp only [(hcond _).1, (hcond _).2]
  rw [← hcast, hfr]
  set q := ⌊1 / p 0⌋₊ with hq
  have hstrict : StrictConvexOn ℝ (Set.Icc 0 (p 0)) fun x : ℝ => x ^ α :=
    (strictConvexOn_rpow hα).subset Set.Icc_subset_Ici_self (convex_Icc 0 (p 0))
  have hf0 : (fun x : ℝ => x ^ α) 0 = 0 := Real.zero_rpow (by linarith)
  have hsum' : ∑ i ∈ range N, p i = q * p 0 + (1 - q * p 0) := by rw [hsum]; ring
  have key := hstrict.sum_eq_mul_add_iff_of_sum_eq hf0 (fun i _ => hpM i) ⟨hr0, hrM⟩ hsum'
  constructor
  · intro heq
    obtain ⟨hval, hcard⟩ := key.1 heq
    exact eq_greedy_of_card hp hanti hN hsum' hM hr0 hval hcard
  · intro hshape
    have e : ∑ᶠ i, p i ^ α = ∑ i ∈ range N, p i ^ α :=
      finsum_comp_eq_sum_range hN (fun x : ℝ => x ^ α) hf0
    rw [← e]
    exact finsum_greedy (fun x : ℝ => x ^ α) hf0 hshape

/-- Equality in the lower bound `M ^ α ≤ J_α(p)`, `α > 1`, holds exactly when `M = 1`. -/
private theorem rpow_lower_eq_iff {α : ℝ} (hα : 1 < α) {p : ℕ → ℝ} {N : ℕ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i ∈ range N, p i = 1) :
    ∑ i ∈ range N, p i ^ α = p 0 ^ α ↔ p 0 = 1 := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0; simp at hsum
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ'] at hsum ⊢
  have hα0 : α ≠ 0 := by linarith
  constructor
  · intro h
    have h0 : ∑ i ∈ range n, p (i + 1) ^ α = 0 := by linarith
    have h1 : ∀ i ∈ range n, p (i + 1) = 0 := fun i hi =>
      (Real.rpow_eq_zero (hp _) hα0).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Real.rpow_nonneg (hp _) _).1 h0 i hi)
    rw [Finset.sum_eq_zero h1] at hsum
    linarith
  · intro h
    have h0 : ∑ i ∈ range n, p (i + 1) = 0 := by linarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp (j + 1)).1 h0
    rw [Finset.sum_eq_zero fun i hi => by rw [h1 i hi, Real.zero_rpow hα0]]
    ring

/-- For `α = 2` the upper bound is `1 - M * (K - 1) * (2 - K * M)` with `K = ⌈1/M⌉`. -/
private theorem upper_bound_sq_eq {M : ℝ} (hM : 0 < M) (hM1 : M ≤ 1) :
    ⌊1 / M⌋ * M ^ 2 + (Int.fract (1 / M) * M) ^ 2 =
      1 - M * (⌈1 / M⌉ - 1) * (2 - ⌈1 / M⌉ * M) := by
  obtain ⟨hcast, hfr, -, -, -⟩ := floor_facts hM hM1
  rw [← hcast, hfr]
  have h1 : 0 ≤ 1 / M := by positivity
  have hfl : (⌊1 / M⌋₊ : ℝ) ≤ 1 / M := Nat.floor_le h1
  have hlt : 1 / M < ⌊1 / M⌋₊ + 1 := Nat.lt_floor_add_one _
  set q := ⌊1 / M⌋₊ with hq
  rcases eq_or_lt_of_le hfl with heq | hlt'
  · have hceil : ⌈1 / M⌉ = (q : ℤ) := by rw [← heq, Int.ceil_natCast]
    have hqM : (q : ℝ) * M = 1 := by rw [heq]; field_simp
    rw [hceil]; push_cast
    linear_combination (2 * M) * hqM
  · have hceil : ⌈1 / M⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [hceil]; push_cast
    ring

/-- **Majorization bounds on homozygosity given the most frequent allele.** A frequency vector
is a sequence $p : \mathbb{N} \to \mathbb{R}$ with $p_i \ge 0$, $p_{i+1} \le p_i$, finitely
many nonzero terms and $\sum_i p_i = 1$: the allele frequencies at a locus in decreasing order,
indexed from $0$. Its largest term is $M = p_0$, and it has at most $I$ alleles when $p_i = 0$
for $i \ge I$. Write $\lfloor x \rfloor$, $\lceil x \rceil$ and
$\{x\} = x - \lfloor x \rfloor$ for the floor, the ceiling and the fractional part, and
$F(p) = \sum_i f(p_i)$.

1. If $f : \mathbb{R} \to \mathbb{R}$ is convex on $[0, \infty)$, $f(0) = 0$ and $f \ge 0$ on
   $[0, 1]$, then every frequency vector satisfies
   $f(M) \le F(p) \le \lfloor 1/M \rfloor \cdot f(M) + f(\{1/M\} \cdot M)$.
2. If $f(0) = 0$ and $0 < M \le 1$, the vector $g$ with $g_i = M$ for $i + 1 < \lceil 1/M \rceil$,
   $g_i = 1 - (\lceil 1/M \rceil - 1) \cdot M$ for $i + 1 = \lceil 1/M \rceil$ and $g_i = 0$
   otherwise is a frequency vector with $g_0 = M$, and
   $F(g) = \lfloor 1/M \rfloor \cdot f(M) + f(\{1/M\} \cdot M)$.
3. If $f$ is as in 1, then every frequency vector with at most $I \ge 2$ alleles satisfies
   $f(M) + (I - 1) \cdot f\bigl((1 - M)/(I - 1)\bigr) \le F(p) \le
   \lfloor 1/M \rfloor \cdot f(M) + f(\{1/M\} \cdot M)$.
4. If $f(0) = 0$, $I \ge 2$ and $1/I \le M \le 1$, the vector $u$ with $u_0 = M$,
   $u_i = (1 - M)/(I - 1)$ for $1 \le i < I$ and $u_i = 0$ for $i \ge I$ is antitone and
   nonnegative, has at most $I$ alleles, sums to $1$, and
   $F(u) = f(M) + (I - 1) \cdot f\bigl((1 - M)/(I - 1)\bigr)$.
5. For $\alpha > 1$ and $J_\alpha(p) = \sum_i p_i^\alpha$, every frequency vector satisfies
   $M^\alpha \le J_\alpha(p) \le \lfloor 1/M \rfloor \cdot M^\alpha + (\{1/M\} \cdot M)^\alpha$;
   the upper bound is attained exactly when $p_i = M$ for $i < \lfloor 1/M \rfloor$,
   $p_i = 1 - \lfloor 1/M \rfloor \cdot M$ for $i = \lfloor 1/M \rfloor$ and $p_i = 0$ otherwise,
   and the lower bound exactly when $M = 1$.
6. For $0 < M \le 1$,
   $\lfloor 1/M \rfloor \cdot M^2 + (\{1/M\} \cdot M)^2 =
   1 - M \cdot (\lceil 1/M \rceil - 1) \cdot (2 - \lceil 1/M \rceil \cdot M)$.
7. Every frequency vector with at most $I \ge 2$ alleles has homozygosity
   $J(p) = \sum_i p_i^2 \ge (I \cdot M^2 - 2 \cdot M + 1)/(I - 1)$, with equality exactly when
   $p_i = (1 - M)/(I - 1)$ for $1 \le i < I$.

No continuity of $f$ and no boundedness of $F$ is assumed (the sums are finite), and items 1
and 2 include $M = 1$.

A. J. Aw and N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
majorization*, J. Math. Biol. 77 (2018), 711–737, state items 1 and 2 in Theorem 3.2, for $f$
continuous, convex and nonnegative on $[0, \infty)$ with $f(0) = 0$, $F$ bounded on frequency
vectors and $M < 1$; items 3 and 4 in Theorem 3.9, for $f$ continuous and convex on
$[0, \infty)$ and nonnegative on $[0, 1]$ with $f(0) = 0$; item 5 in Corollary 3.5; item 6 in
the computation after Theorem 3.2 that derives Theorem 3.1, there for $M < 1$; and item 7 in
Theorem 3.8, for $M < 1$. -/
theorem majorization_bounds_of_most_frequent_allele :
    (∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) f → f 0 = 0 → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) →
      ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → Antitone p → (Function.support p).Finite →
        ∑ᶠ i, p i = 1 →
        f (p 0) ≤ ∑ᶠ i, f (p i) ∧
          ∑ᶠ i, f (p i) ≤ ⌊1 / p 0⌋ * f (p 0) + f (Int.fract (1 / p 0) * p 0)) ∧
    (∀ f : ℝ → ℝ, f 0 = 0 → ∀ M : ℝ, 0 < M → M ≤ 1 → ∀ g : ℕ → ℝ,
      (∀ i, g i = if (i : ℤ) + 1 < ⌈1 / M⌉ then M
        else if (i : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) →
      (∀ i, 0 ≤ g i) ∧ Antitone g ∧ (Function.support g).Finite ∧ ∑ᶠ i, g i = 1 ∧ g 0 = M ∧
        ∑ᶠ i, f (g i) = ⌊1 / M⌋ * f M + f (Int.fract (1 / M) * M)) ∧
    (∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) f → f 0 = 0 → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) →
      ∀ I : ℕ, 2 ≤ I → ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → Antitone p → (∀ i, I ≤ i → p i = 0) →
        ∑ᶠ i, p i = 1 →
        f (p 0) + (I - 1) * f ((1 - p 0) / (I - 1)) ≤ ∑ᶠ i, f (p i) ∧
          ∑ᶠ i, f (p i) ≤ ⌊1 / p 0⌋ * f (p 0) + f (Int.fract (1 / p 0) * p 0)) ∧
    (∀ f : ℝ → ℝ, f 0 = 0 → ∀ I : ℕ, 2 ≤ I → ∀ M : ℝ, 1 / I ≤ M → M ≤ 1 → ∀ u : ℕ → ℝ,
      (∀ i, u i = if i = 0 then M else if i < I then (1 - M) / (I - 1) else 0) →
      (∀ i, 0 ≤ u i) ∧ Antitone u ∧ (∀ i, I ≤ i → u i = 0) ∧ ∑ᶠ i, u i = 1 ∧ u 0 = M ∧
        ∑ᶠ i, f (u i) = f M + (I - 1) * f ((1 - M) / (I - 1))) ∧
    (∀ α : ℝ, 1 < α → ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → Antitone p →
      (Function.support p).Finite → ∑ᶠ i, p i = 1 →
        p 0 ^ α ≤ ∑ᶠ i, p i ^ α ∧
        ∑ᶠ i, p i ^ α ≤ ⌊1 / p 0⌋ * p 0 ^ α + (Int.fract (1 / p 0) * p 0) ^ α ∧
        (∑ᶠ i, p i ^ α = ⌊1 / p 0⌋ * p 0 ^ α + (Int.fract (1 / p 0) * p 0) ^ α ↔
          ∀ i, p i = if (i : ℤ) < ⌊1 / p 0⌋ then p 0
            else if (i : ℤ) = ⌊1 / p 0⌋ then 1 - ⌊1 / p 0⌋ * p 0 else 0) ∧
        (∑ᶠ i, p i ^ α = p 0 ^ α ↔ p 0 = 1)) ∧
    (∀ M : ℝ, 0 < M → M ≤ 1 →
      ⌊1 / M⌋ * M ^ 2 + (Int.fract (1 / M) * M) ^ 2 =
        1 - M * (⌈1 / M⌉ - 1) * (2 - ⌈1 / M⌉ * M)) ∧
    (∀ I : ℕ, 2 ≤ I → ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → Antitone p → (∀ i, I ≤ i → p i = 0) →
      ∑ᶠ i, p i = 1 →
        (I * p 0 ^ 2 - 2 * p 0 + 1) / (I - 1) ≤ ∑ᶠ i, p i ^ 2 ∧
        (∑ᶠ i, p i ^ 2 = (I * p 0 ^ 2 - 2 * p 0 + 1) / (I - 1) ↔
          ∀ i, 1 ≤ i → i < I → p i = (1 - p 0) / (I - 1))) := by
  refine ⟨?_, fun f hf0 M hM hM1 g hg => greedy_attains hf0 hM hM1 hg, ?_,
    fun f hf0 I hI M hIM hM1 u hu => even_attains hf0 hI hIM hM1 hu, ?_,
    fun M hM hM1 => upper_bound_sq_eq hM hM1, ?_⟩
  · intro f hf hf0 hfnn p hp hanti hfin hsum
    obtain ⟨N, hN⟩ := exists_eq_zero_of_le hfin
    rw [finsum_eq_sum_range hN] at hsum
    rw [finsum_comp_eq_sum_range hN f hf0]
    exact ⟨lower_bound hfnn hp hanti hsum, upper_bound hf hf0 hp hanti hsum⟩
  · intro f hf hf0 hfnn I hI p hp hanti hvan hsum
    rw [finsum_eq_sum_range hvan] at hsum
    rw [finsum_comp_eq_sum_range hvan f hf0]
    refine ⟨?_, upper_bound hf hf0 hp hanti hsum⟩
    obtain ⟨n, rfl⟩ : ∃ n, I = n + 2 := ⟨I - 2, by omega⟩
    have hn : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
    rw [hn]
    exact jensen_lower hf hp hsum
  · intro α hα p hp hanti hfin hsum
    obtain ⟨N, hN⟩ := exists_eq_zero_of_le hfin
    rw [finsum_eq_sum_range hN] at hsum
    have hf0 : (fun x : ℝ => x ^ α) 0 = 0 := Real.zero_rpow (by linarith)
    have e : ∑ᶠ i, p i ^ α = ∑ i ∈ range N, p i ^ α :=
      finsum_comp_eq_sum_range hN (fun x : ℝ => x ^ α) hf0
    rw [e]
    have hconv : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ α := convexOn_rpow hα.le
    have hfnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (fun x : ℝ => x ^ α) x :=
      fun x hx => Real.rpow_nonneg hx.1 α
    exact ⟨lower_bound hfnn hp hanti hsum, upper_bound hconv hf0 hp hanti hsum,
      rpow_upper_eq_iff hα hp hanti hN hsum, rpow_lower_eq_iff hα hp hsum⟩
  · intro I hI p hp hanti hvan hsum
    rw [finsum_eq_sum_range hvan] at hsum
    have e : ∑ᶠ i, p i ^ 2 = ∑ i ∈ range I, p i ^ 2 :=
      finsum_comp_eq_sum_range hvan (fun x : ℝ => x ^ 2) (by simp)
    rw [e]
    obtain ⟨n, rfl⟩ : ∃ n, I = n + 2 := ⟨I - 2, by omega⟩
    have hI1 : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
    have hI2 : ((n + 2 : ℕ) : ℝ) = n + 2 := by push_cast; ring
    rw [hI1, hI2, sum_sq_eq hsum]
    have hnn : 0 ≤ ∑ i ∈ range (n + 1), (p (i + 1) - (1 - p 0) / (n + 1)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨le_add_of_nonneg_right hnn, ?_⟩
    rw [add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    constructor
    · intro h i hi1 hi2
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := h j (Finset.mem_range.2 (by omega))
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact this
    · intro h i hi
      rw [h (i + 1) (by omega) (by simp at hi; omega), sub_self]
      ring

end Domains.Biology.PopulationGenetics.HomozygosityMajorization
