/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import MathlibExt.Analysis.Convex.GreedyMajorization

/-!
# Rényi entropy bounds given the largest entry

A ranked frequency vector is a sequence `p : ℕ → ℝ`: nonnegative, antitone, with finitely many
nonzero terms and `∑ᶠ i, p i = 1`, such as the allele frequencies at a locus or the abundances of
the species of a community, in decreasing order. It has length at most `I` when `p i = 0` for
`i ≥ I`, and its largest entry is `M = p 0`. For an order `α ∈ (0, 1) ∪ (1, ∞)`, its Rényi
entropy is `H_α(p) = 1 / (1 - α) * log J_α(p)`, where `J_α(p) = ∑ᶠ i, p i ^ α` and `log` is the
natural logarithm. The analogous bounds for the Shannon entropy are
`MathlibExt.InformationTheory.RankedEntropyBounds.entropy_bounds_of_largest_entry`.

With length at most `I ≥ 2`, `1/I ≤ M ≤ 1` and `L_α(M) ≤ H_α(p) ≤ U_α(M, I)`, where
`L_α(M) = 1 / (1 - α) * log (⌊1/M⌋ * M ^ α + (1 - M * ⌊1/M⌋) ^ α)` and
`U_α(M, I) = 1 / (1 - α) * log (M ^ α + (I - 1) * ((1 - M) / (I - 1)) ^ α)`. Equality holds on
the right exactly at the even vector `u = (M, (1 - M) / (I - 1), …, (1 - M) / (I - 1), 0, …)`,
with `I - 1` entries `(1 - M) / (I - 1)`, and on the left exactly at the greedy vector
`t = (M, …, M, 1 - M * ⌊1/M⌋, 0, …)`, with `⌊1/M⌋` entries `M`, which is also
`(M, …, M, 1 - (⌈1/M⌉ - 1) * M, 0, …)`, with `⌈1/M⌉ - 1` entries `M`. For every `M ∈ [1/I, 1]`,
`t` and `u` are ranked frequency vectors of length at most `I` with largest entry `M`, and
`L_α(M) = H_α(t)`, `U_α(M, I) = H_α(u)`. With no bound on the length, `H_α` is unbounded above
on the ranked frequency vectors with largest entry `M ∈ (0, 1)` when `α < 1`, while
`H_α(p) ≤ α / (α - 1) * log (1/M)` for every ranked frequency vector when `α > 1`.

The map `J ↦ 1 / (1 - α) * log J` is increasing on `(0, ∞)` for `α < 1` and decreasing for
`α > 1`, so the bounds are bounds on `J_α`: the greedy majorization bound
`ConvexOn.sum_le_mul_add_of_sum_eq`, for the convex `x ↦ x ^ α` when `α > 1` and `x ↦ -x ^ α`
when `α < 1`, and Jensen's inequality for the `I - 1` entries after the largest. The equality
case on the right is that of Jensen's inequality. On the left it is that of the greedy bound,
`StrictConvexOn.sum_eq_mul_add_iff_of_sum_eq`, which among antitone vectors leaves only `t`.

## Main result

* `renyi_entropy_bounds_of_largest_entry`

## References

* A. J. Aw, N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
  majorization*, J. Math. Biol. 77 (2018), 711–737, Equation (2.1), Corollary 3.5, Theorem 3.9,
  Equations (3.11), (3.12), (3.15), (3.17) and (3.18) and Corollary 3.19,
  <https://doi.org/10.1007/s00285-018-1226-x>.
-/

public section

open Finset Filter

namespace MathlibExt.InformationTheory.RankedRenyiEntropyBounds

-- `finsum_comp_eq_sum_range`, `exists_eq_zero_of_le`, `freq_facts`, `floor_facts`,
-- `ceil_form_eq_floor_form`, `finsum_greedy`, `greedy_props`, `even_facts` and
-- `eq_greedy_of_card` are adapted from private lemmas of
-- `Domains/Biology/PopulationGenetics/HomozygosityMajorization.lean`, which proves the
-- corresponding bounds on the `α`-homozygosity `J_α`.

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

/-- A sum over a sequence that vanishes from `N` on is its sum over `range N`. -/
private theorem finsum_eq_sum_range {p : ℕ → ℝ} {N : ℕ} (hN : ∀ i, N ≤ i → p i = 0) :
    ∑ᶠ i, p i = ∑ i ∈ range N, p i :=
  finsum_comp_eq_sum_range hN id rfl

/-- A sequence that vanishes from `N` on has finite support. -/
private theorem support_finite {p : ℕ → ℝ} {N : ℕ} (hN : ∀ i, N ≤ i → p i = 0) :
    (Function.support p).Finite :=
  (Set.finite_Iio N).subset fun i hi => by
    by_contra h
    exact hi (hN i (not_lt.1 h))

/-- A sequence with finite support vanishes from some index on. -/
private theorem exists_eq_zero_of_le {p : ℕ → ℝ} (hfin : (Function.support p).Finite) :
    ∃ N, ∀ i, N ≤ i → p i = 0 := by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun i hi => ?_⟩
  by_contra h
  have := hB (Function.mem_support.2 h)
  omega

/-- A nonnegative antitone sequence whose sum over `range N` is `1` has its largest term `p 0` in
`[1/N, 1]`, hence positive, and every term in `[0, p 0]`. -/
private theorem freq_facts {p : ℕ → ℝ} {N : ℕ} (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p)
    (hsum : ∑ i ∈ range N, p i = 1) :
    1 / (N : ℝ) ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 < p 0 ∧ ∀ i, p i ∈ Set.Icc 0 (p 0) := by
  have hle : ∀ i, p i ≤ p 0 := fun i => hanti (Nat.zero_le i)
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hsum
    · exact h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNM : 1 ≤ (N : ℝ) * p 0 := by
    calc (1 : ℝ) = ∑ i ∈ range N, p i := hsum.symm
      _ ≤ ∑ _i ∈ range N, p 0 := Finset.sum_le_sum fun i _ => hle i
      _ = N * p 0 := by simp
  refine ⟨?_, ?_, ?_, fun i => ⟨hp i, hle i⟩⟩
  · rw [div_le_iff₀ hNpos]; linarith
  · rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_range.2 hN)
  · exact pos_of_mul_pos_right (by linarith) hNpos.le

/-- For `M > 0`: `⌊1/M⌋₊` and `⌊1/M⌋` agree, `{1/M} * M = 1 - M * ⌊1/M⌋`, and this lies in
`[0, M)`. -/
private theorem floor_facts {M : ℝ} (hM : 0 < M) :
    ((⌊1 / M⌋₊ : ℕ) : ℝ) = (⌊1 / M⌋ : ℝ) ∧ Int.fract (1 / M) * M = 1 - M * ⌊1 / M⌋ ∧
      0 ≤ 1 - M * ⌊1 / M⌋ ∧ 1 - M * ⌊1 / M⌋ < M := by
  have h1 : 0 ≤ 1 / M := by positivity
  have hfr : Int.fract (1 / M) * M = 1 - M * ⌊1 / M⌋ := by
    rw [← Int.self_sub_floor]
    field_simp
  refine ⟨natCast_floor_eq_intCast_floor h1, hfr, ?_, ?_⟩
  · rw [← hfr]
    exact mul_nonneg (Int.fract_nonneg _) hM.le
  · rw [← hfr]
    calc Int.fract (1 / M) * M < 1 * M := mul_lt_mul_of_pos_right (Int.fract_lt_one _) hM
      _ = M := one_mul M

/-- The map `J ↦ 1 / (1 - α) * log J` is increasing on `(0, ∞)` for `α < 1`. -/
private theorem renyi_le_iff_of_lt_one {α a b : ℝ} (hα : α < 1) (ha : 0 < a) (hb : 0 < b) :
    1 / (1 - α) * Real.log a ≤ 1 / (1 - α) * Real.log b ↔ a ≤ b := by
  have h : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  rw [mul_le_mul_iff_of_pos_left h, Real.log_le_log_iff ha hb]

/-- The map `J ↦ 1 / (1 - α) * log J` is decreasing on `(0, ∞)` for `α > 1`. -/
private theorem renyi_le_iff_of_one_lt {α a b : ℝ} (hα : 1 < α) (ha : 0 < a) (hb : 0 < b) :
    1 / (1 - α) * Real.log a ≤ 1 / (1 - α) * Real.log b ↔ b ≤ a := by
  have h : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  rw [mul_le_mul_left_of_neg h, Real.log_le_log_iff hb ha]

/-- The map `J ↦ 1 / (1 - α) * log J` is injective on `(0, ∞)` for `α ≠ 1`. -/
private theorem renyi_eq_iff {α a b : ℝ} (hα : α ≠ 1) (ha : 0 < a) (hb : 0 < b) :
    1 / (1 - α) * Real.log a = 1 / (1 - α) * Real.log b ↔ a = b := by
  have h : 1 / (1 - α) ≠ 0 := one_div_ne_zero (sub_ne_zero.2 (Ne.symm hα))
  rw [mul_right_inj' h]
  exact Real.log_injOn_pos.eq_iff (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb)

/-- For `0 < M`, the greedy vector with `⌈1/M⌉ - 1` entries `M` followed by
`1 - (⌈1/M⌉ - 1) * M` is the one with `⌊1/M⌋₊` entries `M` followed by `1 - M * ⌊1/M⌋`: if `1/M`
is an integer, both have `1/M` entries `M`, the next entry of the second being `0`, and otherwise
`⌈1/M⌉ = ⌊1/M⌋ + 1`. -/
private theorem ceil_form_eq_floor_form {M : ℝ} (hM : 0 < M) (i : ℕ) :
    (if (i : ℤ) + 1 < ⌈1 / M⌉ then M
      else if (i : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) =
    if i < ⌊1 / M⌋₊ then M else if i = ⌊1 / M⌋₊ then 1 - M * ⌊1 / M⌋ else 0 := by
  have h1 : 0 ≤ 1 / M := by positivity
  rw [← natCast_floor_eq_intCast_floor h1]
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

/-- For `0 < M`, the comparisons with `⌊1/M⌋` that define the greedy vector can be made with
`⌊1/M⌋₊`. -/
private theorem floor_form_eq_natFloor_form {M : ℝ} (hM : 0 < M) (i : ℕ) :
    (if (i : ℤ) < ⌊1 / M⌋ then M else if (i : ℤ) = ⌊1 / M⌋ then 1 - M * ⌊1 / M⌋ else 0) =
    if i < ⌊1 / M⌋₊ then M else if i = ⌊1 / M⌋₊ then 1 - M * ⌊1 / M⌋ else 0 := by
  have hqz : ((⌊1 / M⌋₊ : ℕ) : ℤ) = ⌊1 / M⌋ := Int.natCast_floor_eq_floor (by positivity)
  have h1 : (i : ℤ) < ⌊1 / M⌋ ↔ i < ⌊1 / M⌋₊ := by rw [← hqz]; exact Nat.cast_lt
  have h2 : (i : ℤ) = ⌊1 / M⌋ ↔ i = ⌊1 / M⌋₊ := by rw [← hqz]; exact Nat.cast_inj
  simp only [h1, h2]

/-- The value of `∑ᶠ i, g (t i)` at the greedy vector `t = (M, …, M, r, 0, …)`, with `q` entries
`M`, for `g 0 = 0`. -/
private theorem finsum_greedy (g : ℝ → ℝ) (hg : g 0 = 0) {q : ℕ} {M r : ℝ} {t : ℕ → ℝ}
    (ht : ∀ i, t i = if i < q then M else if i = q then r else 0) :
    ∑ᶠ i, g (t i) = q * g M + g r := by
  rw [finsum_comp_eq_sum_range (N := q + 1) (fun i hi => by
    rw [ht, ite_eq_right (by omega), ite_eq_right (by omega)]) g hg, Finset.sum_range_succ,
    ht q, ite_eq_right (lt_irrefl q), ite_eq_left rfl,
    Finset.sum_congr rfl fun i hi => by rw [ht, ite_eq_left (Finset.mem_range.1 hi)]]
  simp

/-- The greedy vector `(M, …, M, r, 0, …)` with `0 ≤ r ≤ M` is nonnegative and antitone. -/
private theorem greedy_props {q : ℕ} {M r : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ M) {t : ℕ → ℝ}
    (ht : ∀ i, t i = if i < q then M else if i = q then r else 0) :
    (∀ i, 0 ≤ t i) ∧ Antitone t := by
  have hM : 0 ≤ M := hr0.trans hrM
  refine ⟨fun i => ?_, antitone_nat_of_succ_le fun n => ?_⟩
  · rw [ht]; split_ifs <;> linarith
  · rw [ht, ht]; split_ifs <;> linarith

/-- The greedy vector `t`, with `⌊1/M⌋` entries `M` followed by `1 - M * ⌊1/M⌋`, for
`1/I ≤ M ≤ 1` and `I ≥ 1`: it is nonnegative and antitone, vanishes from `I` on, sums to `1`,
has `t 0 = M`, and `∑ᶠ i, g (t i) = ⌊1/M⌋ * g M + g (1 - M * ⌊1/M⌋)` for `g 0 = 0`. -/
private theorem greedy_facts {I : ℕ} (hI : 1 ≤ I) {M : ℝ} (hIM : 1 / (I : ℝ) ≤ M) (hM1 : M ≤ 1)
    {t : ℕ → ℝ} (ht : ∀ i, t i = if (i : ℤ) < ⌊1 / M⌋ then M
      else if (i : ℤ) = ⌊1 / M⌋ then 1 - M * ⌊1 / M⌋ else 0) :
    (∀ i, 0 ≤ t i) ∧ Antitone t ∧ (∀ i, I ≤ i → t i = 0) ∧ ∑ᶠ i, t i = 1 ∧ t 0 = M ∧
      ∀ g : ℝ → ℝ, g 0 = 0 → ∑ᶠ i, g (t i) = ⌊1 / M⌋ * g M + g (1 - M * ⌊1 / M⌋) := by
  have hIpos : (0 : ℝ) < I := by exact_mod_cast hI
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hIM
  obtain ⟨hcast, -, hr0, hrM⟩ := floor_facts hM
  have hq1 : 1 ≤ ⌊1 / M⌋₊ := by rw [Nat.one_le_floor_iff, le_div_iff₀ hM]; linarith
  have ht' : ∀ i, t i = if i < ⌊1 / M⌋₊ then M
      else if i = ⌊1 / M⌋₊ then 1 - M * ⌊1 / M⌋ else 0 := fun i => by
    rw [ht, floor_form_eq_natFloor_form hM i]
  obtain ⟨hnn, hanti⟩ := greedy_props hr0 hrM.le ht'
  refine ⟨hnn, hanti, fun i hi => ?_, ?_, ?_, fun g hg => ?_⟩
  · -- `⌊1/M⌋ ≤ 1/M ≤ I`, with equality throughout when the entry at `⌊1/M⌋ = I` is reached
    have hfl : ((⌊1 / M⌋₊ : ℕ) : ℝ) ≤ 1 / M := Nat.floor_le (by positivity)
    have h1M : 1 / M ≤ I := by
      rw [div_le_iff₀ hIpos] at hIM
      rw [div_le_iff₀ hM]
      linarith
    have hiI : (I : ℝ) ≤ i := by exact_mod_cast hi
    rw [ht']
    split_ifs with h1 h2
    · exfalso
      have : (i : ℝ) < (⌊1 / M⌋₊ : ℕ) := by exact_mod_cast h1
      linarith
    · have hq : (⌊1 / M⌋ : ℝ) = i := by rw [← hcast, h2]
      have h1 : 1 / M = i := le_antisymm (h1M.trans hiI) (h2 ▸ hfl)
      rw [hq, ← h1]
      field_simp
      ring
    · rfl
  · have h := finsum_greedy id rfl ht'
    simp only [id] at h
    rw [h, hcast]
    ring
  · rw [ht', ite_eq_left (by omega)]
  · rw [finsum_greedy g hg ht', hcast]

/-- The vector `u = (M, (1 - M) / (I - 1), …, (1 - M) / (I - 1), 0, …)`, with `I - 1` entries
`(1 - M) / (I - 1)`, for `I ≥ 2` and `1/I ≤ M ≤ 1`: it is nonnegative and antitone, vanishes
from `I` on, sums to `1`, has `u 0 = M`, and `∑ᶠ i, g (u i) = g M + (I - 1) * g ((1 - M) / (I - 1))`
for `g 0 = 0`. -/
private theorem even_facts {I : ℕ} (hI : 2 ≤ I) {M : ℝ} (hIM : 1 / (I : ℝ) ≤ M) (hM1 : M ≤ 1)
    {u : ℕ → ℝ} (hu : ∀ i, u i = if i = 0 then M else if i < I then (1 - M) / (I - 1) else 0) :
    (∀ i, 0 ≤ u i) ∧ Antitone u ∧ (∀ i, I ≤ i → u i = 0) ∧ ∑ᶠ i, u i = 1 ∧ u 0 = M ∧
      ∀ g : ℝ → ℝ, g 0 = 0 → ∑ᶠ i, g (u i) = g M + (I - 1) * g ((1 - M) / (I - 1)) := by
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
  refine ⟨fun i => ?_, antitone_nat_of_succ_le fun i => ?_, hvan, ?_, ?_, fun g hg => ?_⟩
  · rw [hu]; split_ifs <;> linarith
  · rw [hu, hu]; split_ifs <;> first | contradiction | linarith
  · have h := htail id
    simp only [id] at h
    rw [finsum_eq_sum_range hvan, Finset.sum_range_succ', h, hu 0, ite_eq_left rfl]
    field_simp
    ring
  · rw [hu, ite_eq_left rfl]
  · rw [finsum_comp_eq_sum_range hvan g hg, Finset.sum_range_succ', htail g, hu 0,
      ite_eq_left rfl]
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

/-- For `0 < α < 1`, a nonnegative antitone sequence whose sum over `range (n + 2)` is `1`, with
largest term `M = p 0`, satisfies `⌊1/M⌋ * M ^ α + (1 - M * ⌊1/M⌋) ^ α ≤ ∑ i < n + 2, p i ^ α`
and `∑ i < n + 2, p i ^ α ≤ M ^ α + (n + 1) * ((1 - M) / (n + 1)) ^ α`: the greedy
majorization bound for the convex `x ↦ -x ^ α`, and Jensen's inequality for the concave
`x ↦ x ^ α` and the `n + 1` terms after the largest. -/
private theorem rpow_sum_bounds_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p) (hsum : ∑ i ∈ range (n + 2), p i = 1) :
    ⌊1 / p 0⌋ * p 0 ^ α + (1 - p 0 * ⌊1 / p 0⌋) ^ α ≤ ∑ i ∈ range (n + 2), p i ^ α ∧
      ∑ i ∈ range (n + 2), p i ^ α ≤ p 0 ^ α + (n + 1) * ((1 - p 0) / (n + 1)) ^ α := by
  obtain ⟨-, -, hM, hpM⟩ := freq_facts hp hanti hsum
  obtain ⟨hcast, -, hr0, hrM⟩ := floor_facts hM
  have hconc : ConcaveOn ℝ (Set.Ici 0) fun x : ℝ => x ^ α := Real.concaveOn_rpow hα0.le hα1.le
  constructor
  · have hconv : ConvexOn ℝ (Set.Icc 0 (p 0)) fun x : ℝ => -x ^ α :=
      hconc.neg.subset Set.Icc_subset_Ici_self (convex_Icc 0 (p 0))
    have h := hconv.sum_le_mul_add_of_sum_eq (q := ⌊1 / p 0⌋₊) (r := 1 - p 0 * ⌊1 / p 0⌋)
      (by simp [Real.zero_rpow hα0.ne']) (fun i _ => hpM i) ⟨hr0, hrM.le⟩
      (by rw [hsum, hcast]; ring)
    simp only [Finset.sum_neg_distrib, hcast] at h
    linarith
  · rw [Finset.sum_range_succ'] at hsum ⊢
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hJ := hconc.le_map_sum (t := range (n + 1)) (w := fun _ => 1 / ((n : ℝ) + 1))
      (p := fun i => p (i + 1)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp)
      (fun i _ => hp (i + 1))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    have hs : ∑ i ∈ range (n + 1), p (i + 1) = 1 - p 0 := by linarith
    have h1 : 1 / ((n : ℝ) + 1) * (1 - p 0) = (1 - p 0) / (n + 1) := by ring
    rw [hs, h1] at hJ
    have h2 := mul_le_mul_of_nonneg_left hJ hn.le
    rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at h2
    linarith

/-- For `α > 1`, a nonnegative antitone sequence whose sum over `range (n + 2)` is `1`, with
largest term `M = p 0`, satisfies `M ^ α + (n + 1) * ((1 - M) / (n + 1)) ^ α ≤ ∑ i < n + 2, p i ^ α`
and `∑ i < n + 2, p i ^ α ≤ ⌊1/M⌋ * M ^ α + (1 - M * ⌊1/M⌋) ^ α`: Jensen's inequality for the
convex `x ↦ x ^ α` and the `n + 1` terms after the largest, and the greedy majorization bound. -/
private theorem rpow_sum_bounds_of_one_lt {α : ℝ} (hα : 1 < α) {n : ℕ} {p : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p) (hsum : ∑ i ∈ range (n + 2), p i = 1) :
    p 0 ^ α + (n + 1) * ((1 - p 0) / (n + 1)) ^ α ≤ ∑ i ∈ range (n + 2), p i ^ α ∧
      ∑ i ∈ range (n + 2), p i ^ α ≤ ⌊1 / p 0⌋ * p 0 ^ α + (1 - p 0 * ⌊1 / p 0⌋) ^ α := by
  obtain ⟨-, -, hM, hpM⟩ := freq_facts hp hanti hsum
  obtain ⟨hcast, -, hr0, hrM⟩ := floor_facts hM
  have hconv : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ α := convexOn_rpow hα.le
  constructor
  · rw [Finset.sum_range_succ'] at hsum ⊢
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hJ := hconv.map_sum_le (t := range (n + 1)) (w := fun _ => 1 / ((n : ℝ) + 1))
      (p := fun i => p (i + 1)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp)
      (fun i _ => hp (i + 1))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    have hs : ∑ i ∈ range (n + 1), p (i + 1) = 1 - p 0 := by linarith
    have h1 : 1 / ((n : ℝ) + 1) * (1 - p 0) = (1 - p 0) / (n + 1) := by ring
    rw [hs, h1] at hJ
    have h2 := mul_le_mul_of_nonneg_left hJ hn.le
    rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at h2
    linarith
  · have h := (hconv.subset Set.Icc_subset_Ici_self
      (convex_Icc 0 (p 0))).sum_le_mul_add_of_sum_eq (q := ⌊1 / p 0⌋₊)
      (r := 1 - p 0 * ⌊1 / p 0⌋) (by simp [Real.zero_rpow (by linarith : α ≠ 0)])
      (fun i _ => hpM i) ⟨hr0, hrM.le⟩ (by rw [hsum, hcast]; ring)
    rw [hcast] at h
    exact h

/-- For `α ∈ (0, 1) ∪ (1, ∞)`, a nonnegative sequence whose sum over `range (n + 2)` is `1`
satisfies `∑ i < n + 2, p i ^ α = p 0 ^ α + (n + 1) * ((1 - p 0) / (n + 1)) ^ α` exactly when
its `n + 1` terms after the first all equal `(1 - p 0) / (n + 1)`: the equality case of Jensen's
inequality for the strictly convex or strictly concave `x ↦ x ^ α`. -/
private theorem rpow_sum_eq_even_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {n : ℕ} {p : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i ∈ range (n + 2), p i = 1) :
    ∑ i ∈ range (n + 2), p i ^ α = p 0 ^ α + (n + 1) * ((1 - p 0) / (n + 1)) ^ α ↔
      ∀ i ∈ range (n + 1), p (i + 1) = (1 - p 0) / (n + 1) := by
  rw [Finset.sum_range_succ'] at hsum ⊢
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hs : ∑ i ∈ range (n + 1), p (i + 1) = 1 - p 0 := by linarith
  have hw : ∑ _i ∈ range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  have hmean : ∑ i ∈ range (n + 1), 1 / ((n : ℝ) + 1) * p (i + 1) = (1 - p 0) / (n + 1) := by
    rw [← Finset.mul_sum, hs]; ring
  have key : ((1 - p 0) / (n + 1)) ^ α =
      ∑ i ∈ range (n + 1), 1 / ((n : ℝ) + 1) * p (i + 1) ^ α ↔
        ∀ j ∈ range (n + 1), p (j + 1) = (1 - p 0) / (n + 1) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have h := (Real.strictConcaveOn_rpow hα0 hlt).map_sum_eq_iff (t := range (n + 1))
        (w := fun _ => 1 / ((n : ℝ) + 1)) (p := fun i => p (i + 1)) (fun _ _ => by positivity)
        hw (fun i _ => hp (i + 1))
      simp only [smul_eq_mul, hmean] at h
      exact h
    · have h := (strictConvexOn_rpow hgt).map_sum_eq_iff (t := range (n + 1))
        (w := fun _ => 1 / ((n : ℝ) + 1)) (p := fun i => p (i + 1)) (fun _ _ => by positivity)
        hw (fun i _ => hp (i + 1))
      simp only [smul_eq_mul, hmean] at h
      exact h
  rw [← key, ← Finset.mul_sum]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- For `α ∈ (0, 1) ∪ (1, ∞)`, a nonnegative antitone sequence that vanishes from `N` on and
sums to `1` over `range N`, with largest term `M = p 0`, satisfies
`∑ i < N, p i ^ α = ⌊1/M⌋ * M ^ α + (1 - M * ⌊1/M⌋) ^ α` exactly when it is the vector with
`⌈1/M⌉ - 1` entries `M` followed by `1 - (⌈1/M⌉ - 1) * M`: the equality case of the greedy
majorization bound for the strictly convex `x ↦ x ^ α` (`α > 1`) or `x ↦ -x ^ α` (`α < 1`),
`StrictConvexOn.sum_eq_mul_add_iff_of_sum_eq`, with `eq_greedy_of_card`. -/
private theorem rpow_sum_eq_greedy_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {N : ℕ}
    {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p) (hN : ∀ i, N ≤ i → p i = 0)
    (hsum : ∑ i ∈ range N, p i = 1) :
    ∑ i ∈ range N, p i ^ α = ⌊1 / p 0⌋ * p 0 ^ α + (1 - p 0 * ⌊1 / p 0⌋) ^ α ↔
      ∀ i, p i = if (i : ℤ) + 1 < ⌈1 / p 0⌉ then p 0
        else if (i : ℤ) + 1 = ⌈1 / p 0⌉ then 1 - (⌈1 / p 0⌉ - 1) * p 0 else 0 := by
  obtain ⟨-, -, hM, hpM⟩ := freq_facts hp hanti hsum
  obtain ⟨hcast, -, hr0, hrM⟩ := floor_facts hM
  have hf0 : (fun x : ℝ => x ^ α) 0 = 0 := Real.zero_rpow hα0.ne'
  simp only [ceil_form_eq_floor_form hM]
  set r := 1 - p 0 * ⌊1 / p 0⌋ with hr
  set q := ⌊1 / p 0⌋₊ with hq
  rw [← hcast]
  have hsum' : ∑ i ∈ range N, p i = q * p 0 + r := by rw [hsum, hr, ← hcast]; ring
  have hx : ∀ i ∈ range N, p i ∈ Set.Icc 0 (p 0) := fun i _ => hpM i
  have hIcc : Set.Icc 0 (p 0) ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  -- the equality case of the greedy bound for `x ↦ x ^ α` or `x ↦ -x ^ α`
  have key : ∑ i ∈ range N, p i ^ α = q * p 0 ^ α + r ^ α ↔
      (∀ i ∈ range N, p i = 0 ∨ p i = r ∨ p i = p 0) ∧
        ((range N).filter fun i => p i = p 0).card = q := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · rw [← ((Real.strictConcaveOn_rpow hα0 hlt).neg.subset hIcc
        (convex_Icc 0 (p 0))).sum_eq_mul_add_iff_of_sum_eq
        (by simp [Real.zero_rpow hα0.ne']) hx ⟨hr0, hrM⟩ hsum']
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith
    · exact ((strictConvexOn_rpow hgt).subset hIcc
        (convex_Icc 0 (p 0))).sum_eq_mul_add_iff_of_sum_eq hf0 hx ⟨hr0, hrM⟩ hsum'
  constructor
  · intro h
    obtain ⟨hval, hcard⟩ := key.1 h
    exact eq_greedy_of_card hp hanti hN hsum' hM hr0 hval hcard
  · intro h
    have e : ∑ i ∈ range N, p i ^ α = ∑ᶠ i, p i ^ α :=
      (finsum_comp_eq_sum_range hN (fun x : ℝ => x ^ α) hf0).symm
    rw [e]
    exact finsum_greedy (fun x : ℝ => x ^ α) hf0 h

/-- **Rényi entropy bounds given the largest entry.** A ranked frequency vector is a sequence
$p : \mathbb{N} \to \mathbb{R}$ with $p_i \ge 0$, $p_{i+1} \le p_i$, finitely many nonzero terms
and $\sum_i p_i = 1$, indexed from $0$: for instance the allele frequencies at a locus, or the
abundances of the species of a community, in decreasing order. Its largest entry is $M = p_0$,
and it has length at most $I$ when $p_i = 0$ for $i \ge I$. For
$\alpha \in (0, 1) \cup (1, \infty)$, its Rényi entropy of order $\alpha$ is
$H_\alpha(p) = \frac{1}{1 - \alpha} \log \sum_i p_i^\alpha$, with the natural logarithm. Write
$\lfloor x \rfloor$ and $\lceil x \rceil$ for the floor and the ceiling. For $I \ge 2$ and
$1/I \le M \le 1$, let $t$ be the vector with $t_i = M$ for $i < \lfloor 1/M \rfloor$,
$t_i = 1 - M \lfloor 1/M \rfloor$ for $i = \lfloor 1/M \rfloor$ and $t_i = 0$ for
$i > \lfloor 1/M \rfloor$, let $u$ be the vector with $u_0 = M$, $u_i = (1 - M)/(I - 1)$ for
$1 \le i < I$ and $u_i = 0$ for $i \ge I$, and put

$$L_\alpha(M) = \frac{1}{1 - \alpha} \log\Bigl[\lfloor 1/M \rfloor M^\alpha +
\bigl(1 - M \lfloor 1/M \rfloor\bigr)^\alpha\Bigr], \qquad
U_\alpha(M, I) = \frac{1}{1 - \alpha} \log\Bigl[M^\alpha +
(I - 1) \Bigl(\frac{1 - M}{I - 1}\Bigr)^\alpha\Bigr].$$

1. If $I \ge 2$, every ranked frequency vector $p$ of length at most $I$ satisfies
   $1/I \le M \le 1$ and, for every $\alpha \in (0, 1) \cup (1, \infty)$,
   $L_\alpha(M) \le H_\alpha(p) \le U_\alpha(M, I)$. Equality holds on the right exactly when
   $p_i = (1 - M)/(I - 1)$ for $1 \le i < I$, that is, when $p = u$, and on the left exactly
   when, with $K = \lceil 1/M \rceil$, $p_i = M$ for $i + 1 < K$, $p_i = 1 - (K - 1) M$ for
   $i + 1 = K$ and $p_i = 0$ for $i + 1 > K$.
2. If $I \ge 2$ and $1/I \le M \le 1$, then $t$ is a ranked frequency vector of length at most
   $I$ with $t_0 = M$; with $K = \lceil 1/M \rceil$, $t_i = M$ for $i + 1 < K$,
   $t_i = 1 - (K - 1) M$ for $i + 1 = K$ and $t_i = 0$ for $i + 1 > K$, so that the equality on
   the left in 1 holds exactly when $p = t$; and $H_\alpha(t) = L_\alpha(M)$ for every
   $\alpha \in (0, 1) \cup (1, \infty)$.
3. If $I \ge 2$ and $1/I \le M \le 1$, then $u$ is a ranked frequency vector of length at most
   $I$ with $u_0 = M$, and $H_\alpha(u) = U_\alpha(M, I)$ for every
   $\alpha \in (0, 1) \cup (1, \infty)$.
4. If $0 < \alpha < 1$ and $0 < M < 1$, then for every real $C$ some ranked frequency vector
   $p$ with $p_0 = M$ has $H_\alpha(p) > C$: with no bound on the length, $H_\alpha$ is
   unbounded above.
5. If $\alpha > 1$, every ranked frequency vector $p$ satisfies
   $H_\alpha(p) \le \frac{\alpha}{\alpha - 1} \log \frac{1}{M}$.

A. J. Aw and N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
majorization*, J. Math. Biol. 77 (2018), 711–737, state 1 to 3 in Corollary 3.19, for allele
frequency vectors $(p_1, \dots, p_I)$ indexed from $1$ and every $\alpha > 0$, the case
$\alpha = 1$ being the Shannon index as a limit: $t$ and $u$ are the vectors of their Equations
(3.11) and (3.12), which the proof of their Theorem 3.9 shows to majorize and to be majorized by
every such vector, and $H_\alpha(t)$ and $H_\alpha(u)$ are written out in their Equations (3.17)
and (3.18). Items 4 and 5 are not stated there: 4 is the analogue for $\alpha < 1$ of their
remark at Equation (3.15) that the Shannon index is unbounded for a fixed $M < 1$ when the
number of alleles is not fixed, and 5 follows from the bound $M^\alpha \le \sum_i p_i^\alpha$ of
their Corollary 3.5. -/
theorem renyi_entropy_bounds_of_largest_entry :
    (∀ I : ℕ, 2 ≤ I → ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → Antitone p → (∀ i, I ≤ i → p i = 0) →
      ∑ᶠ i, p i = 1 →
      1 / I ≤ p 0 ∧ p 0 ≤ 1 ∧
      ∀ α : ℝ, 0 < α → α ≠ 1 →
        1 / (1 - α) * Real.log (⌊1 / p 0⌋ * p 0 ^ α + (1 - p 0 * ⌊1 / p 0⌋) ^ α) ≤
          1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) ∧
        1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) ≤
          1 / (1 - α) * Real.log (p 0 ^ α + (I - 1) * ((1 - p 0) / (I - 1)) ^ α) ∧
        (1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) =
            1 / (1 - α) * Real.log (p 0 ^ α + (I - 1) * ((1 - p 0) / (I - 1)) ^ α) ↔
          ∀ i, 1 ≤ i → i < I → p i = (1 - p 0) / (I - 1)) ∧
        (1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) =
            1 / (1 - α) * Real.log (⌊1 / p 0⌋ * p 0 ^ α + (1 - p 0 * ⌊1 / p 0⌋) ^ α) ↔
          ∀ i, p i = if (i : ℤ) + 1 < ⌈1 / p 0⌉ then p 0
            else if (i : ℤ) + 1 = ⌈1 / p 0⌉ then 1 - (⌈1 / p 0⌉ - 1) * p 0 else 0)) ∧
    (∀ I : ℕ, 2 ≤ I → ∀ M : ℝ, 1 / I ≤ M → M ≤ 1 → ∀ t : ℕ → ℝ,
      (∀ i, t i = if (i : ℤ) < ⌊1 / M⌋ then M
        else if (i : ℤ) = ⌊1 / M⌋ then 1 - M * ⌊1 / M⌋ else 0) →
      (∀ i, 0 ≤ t i) ∧ Antitone t ∧ (∀ i, I ≤ i → t i = 0) ∧ ∑ᶠ i, t i = 1 ∧ t 0 = M ∧
        (∀ i, t i = if (i : ℤ) + 1 < ⌈1 / M⌉ then M
          else if (i : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) ∧
        ∀ α : ℝ, 0 < α → α ≠ 1 →
          1 / (1 - α) * Real.log (∑ᶠ i, t i ^ α) =
            1 / (1 - α) * Real.log (⌊1 / M⌋ * M ^ α + (1 - M * ⌊1 / M⌋) ^ α)) ∧
    (∀ I : ℕ, 2 ≤ I → ∀ M : ℝ, 1 / I ≤ M → M ≤ 1 → ∀ u : ℕ → ℝ,
      (∀ i, u i = if i = 0 then M else if i < I then (1 - M) / (I - 1) else 0) →
      (∀ i, 0 ≤ u i) ∧ Antitone u ∧ (∀ i, I ≤ i → u i = 0) ∧ ∑ᶠ i, u i = 1 ∧ u 0 = M ∧
        ∀ α : ℝ, 0 < α → α ≠ 1 →
          1 / (1 - α) * Real.log (∑ᶠ i, u i ^ α) =
            1 / (1 - α) * Real.log (M ^ α + (I - 1) * ((1 - M) / (I - 1)) ^ α)) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∀ M : ℝ, 0 < M → M < 1 → ∀ C : ℝ, ∃ p : ℕ → ℝ,
      (∀ i, 0 ≤ p i) ∧ Antitone p ∧ (Function.support p).Finite ∧ ∑ᶠ i, p i = 1 ∧
        p 0 = M ∧ C < 1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α)) ∧
    (∀ α : ℝ, 1 < α → ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → Antitone p →
      (Function.support p).Finite → ∑ᶠ i, p i = 1 →
        1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) ≤ α / (α - 1) * Real.log (1 / p 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- bounds and their equality cases
    intro I hI p hp hanti hvan hsumf
    have hsum : ∑ i ∈ range I, p i = 1 := by rw [← finsum_eq_sum_range hvan]; exact hsumf
    obtain ⟨hIM, hM1, hM, -⟩ := freq_facts hp hanti hsum
    refine ⟨hIM, hM1, fun α hα0 hα1 => ?_⟩
    have hf0 : (fun x : ℝ => x ^ α) 0 = 0 := Real.zero_rpow hα0.ne'
    have e : ∑ᶠ i, p i ^ α = ∑ i ∈ range I, p i ^ α :=
      finsum_comp_eq_sum_range hvan (fun x : ℝ => x ^ α) hf0
    obtain ⟨hcast, -, hr0, -⟩ := floor_facts hM
    -- the three arguments of the logarithm are positive
    have hMα : 0 < p 0 ^ α := Real.rpow_pos_of_pos hM α
    have hJ : 0 < ∑ i ∈ range I, p i ^ α :=
      hMα.trans_le (Finset.single_le_sum (f := fun i => p i ^ α)
        (fun i _ => Real.rpow_nonneg (hp i) α) (Finset.mem_range.2 (by omega)))
    have hU : 0 < p 0 ^ α + (I - 1) * ((1 - p 0) / (I - 1)) ^ α := by
      have hI1 : (1 : ℝ) ≤ (I : ℝ) - 1 := by
        have : (2 : ℝ) ≤ I := by exact_mod_cast hI
        linarith
      have : 0 ≤ ((I : ℝ) - 1) * ((1 - p 0) / (I - 1)) ^ α :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) α)
      linarith
    have hL : 0 < ⌊1 / p 0⌋ * p 0 ^ α + (1 - p 0 * ⌊1 / p 0⌋) ^ α := by
      have hq : (1 : ℝ) ≤ ⌊1 / p 0⌋ := by
        rw [← hcast]
        exact_mod_cast Nat.one_le_floor_iff _ |>.2 (by rw [le_div_iff₀ hM]; linarith)
      have := Real.rpow_nonneg hr0 α
      nlinarith
    rw [e]
    obtain ⟨n, rfl⟩ : ∃ n, I = n + 2 := ⟨I - 2, by omega⟩
    have hn : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
    rw [hn] at hU ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · exact (renyi_le_iff_of_lt_one hlt hL hJ).2
          (rpow_sum_bounds_of_lt_one hα0 hlt hp hanti hsum).1
      · exact (renyi_le_iff_of_one_lt hgt hL hJ).2 (rpow_sum_bounds_of_one_lt hgt hp hanti hsum).2
    · rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · exact (renyi_le_iff_of_lt_one hlt hJ hU).2
          (rpow_sum_bounds_of_lt_one hα0 hlt hp hanti hsum).2
      · exact (renyi_le_iff_of_one_lt hgt hJ hU).2 (rpow_sum_bounds_of_one_lt hgt hp hanti hsum).1
    · rw [renyi_eq_iff hα1 hJ hU, rpow_sum_eq_even_iff hα0 hα1 hp hsum]
      constructor
      · intro h i hi1 hi2
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact h j (Finset.mem_range.2 (by omega))
      · intro h j hj
        exact h (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)
    · rw [renyi_eq_iff hα1 hJ hL]
      exact rpow_sum_eq_greedy_iff hα0 hα1 hp hanti hvan hsum
  · -- the vector `t`
    intro I hI M hIM hM1 t ht
    have hM : 0 < M := lt_of_lt_of_le (by positivity) hIM
    obtain ⟨hnn, hanti, hvan, hsum, h0, hval⟩ := greedy_facts (by omega) hIM hM1 ht
    refine ⟨hnn, hanti, hvan, hsum, h0, fun i => ?_, fun α hα0 hα1 => ?_⟩
    · rw [ht, floor_form_eq_natFloor_form hM i, ceil_form_eq_floor_form hM i]
    · rw [show ∑ᶠ i, t i ^ α = ⌊1 / M⌋ * M ^ α + (1 - M * ⌊1 / M⌋) ^ α from
        hval (fun x : ℝ => x ^ α) (Real.zero_rpow hα0.ne')]
  · -- the vector `u`
    intro I hI M hIM hM1 u hu
    obtain ⟨hnn, hanti, hvan, hsum, h0, hval⟩ := even_facts hI hIM hM1 hu
    refine ⟨hnn, hanti, hvan, hsum, h0, fun α hα0 hα1 => ?_⟩
    rw [show ∑ᶠ i, u i ^ α = M ^ α + (I - 1) * ((1 - M) / (I - 1)) ^ α from
      hval (fun x : ℝ => x ^ α) (Real.zero_rpow hα0.ne')]
  · -- unbounded for `α < 1` with no bound on the length
    intro α hα0 hα1 M hM0 hM1 C
    have hA : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
    have hB : 0 < (1 - M) ^ α := Real.rpow_pos_of_pos (by linarith) α
    -- `(n + 1) * ((1 - M) / (n + 1)) ^ α = (1 - M) ^ α * (n + 1) ^ (1 - α)` grows without bound
    have hlim : Tendsto (fun n : ℕ => 1 / (1 - α) *
        Real.log (M ^ α + ((n : ℝ) + 1) * ((1 - M) / ((n : ℝ) + 1)) ^ α)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - α)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ => M ^ α + ((n : ℝ) + 1) * ((1 - M) / ((n : ℝ) + 1)) ^ α)
          atTop atTop := by
        refine tendsto_atTop_add_const_left _ _ ((h1.const_mul_atTop hB).congr fun n => ?_)
        have hn : (0 : ℝ) < n + 1 := by positivity
        rw [Real.div_rpow (by linarith) hn.le, Real.rpow_sub hn, Real.rpow_one]
        field_simp
      exact (Real.tendsto_log_atTop.comp h2).const_mul_atTop hA
    obtain ⟨n, hnC, hnM⟩ :=
      ((hlim.eventually_gt_atTop C).and (eventually_ge_atTop ⌈1 / M⌉₊)).exists
    have hIM : 1 / ((n + 2 : ℕ) : ℝ) ≤ M := by
      have h1 : 1 / M ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnM)
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hM0] at h1
      push_cast
      nlinarith
    obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = if i = 0 then M
        else if i < n + 2 then (1 - M) / ((n + 2 : ℕ) - 1) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨hnn, hanti, hvan, hsum, h0, hval⟩ := even_facts (by omega) hIM hM1.le hu
    refine ⟨u, hnn, hanti, support_finite hvan, hsum, h0, ?_⟩
    have hn : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
    have hval' : ∑ᶠ i, u i ^ α = M ^ α + ((n : ℝ) + 1) * ((1 - M) / ((n : ℝ) + 1)) ^ α := by
      rw [← hn]; exact hval (fun x : ℝ => x ^ α) (Real.zero_rpow hα0.ne')
    rw [hval']
    exact hnC
  · -- for `α > 1`, the bound `M ^ α ≤ J_α(p)` with no bound on the length
    intro α hα p hp hanti hfin hsumf
    obtain ⟨N, hN⟩ := exists_eq_zero_of_le hfin
    have hsum : ∑ i ∈ range N, p i = 1 := by rw [← finsum_eq_sum_range hN]; exact hsumf
    obtain ⟨-, -, hM, -⟩ := freq_facts hp hanti hsum
    have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hsum
      · exact h
    have hle : p 0 ^ α ≤ ∑ᶠ i, p i ^ α := by
      rw [finsum_comp_eq_sum_range hN (fun x : ℝ => x ^ α) (Real.zero_rpow (by linarith))]
      exact Finset.single_le_sum (f := fun i => p i ^ α) (fun i _ => Real.rpow_nonneg (hp i) α)
        (Finset.mem_range.2 hN0)
    have hneg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
    calc 1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) ≤ 1 / (1 - α) * Real.log (p 0 ^ α) :=
          mul_le_mul_of_nonpos_left (Real.log_le_log (Real.rpow_pos_of_pos hM α) hle) hneg.le
      _ = α / (α - 1) * Real.log (1 / p 0) := by
          have hα1 : 1 - α ≠ 0 := by linarith
          have hα1' : α - 1 ≠ 0 := by linarith
          rw [Real.log_rpow hM, one_div (p 0), Real.log_inv]
          field_simp
          ring

end MathlibExt.InformationTheory.RankedRenyiEntropyBounds
