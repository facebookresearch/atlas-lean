/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.ExponentialUpperBound

/-!
# Counts and bounds for diversity statistics

For type counts with total `N`, the sum of their squares is `N + 2 * k`, where `k` counts
pairs of observations of the same type. There are at most `N.choose 2` such pairs.

For a probability vector on at least two cells with at least two nonzero masses, the
Shannon bounds at fixed maximum follow from concavity. To obtain the lower bound, pack
mass into cells at the cap, leaving at most one partial cell. For the upper bound,
average the cells other than one attaining the maximum.

## References

* Bradley K. Moon and Noah A. Rosenberg, *Integer Sequences for Diversity Statistics*,
  Journal of Integer Sequences 29 (2026), Article 26.1.5, pp. 1–14,
  Proposition 2 (p. 3) and equations (3)–(4).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Rosenberg/rosen5.pdf
* Alan J. Aw and Noah A. Rosenberg, *Bounding measures of genetic similarity and diversity
  using majorization*, Journal of Mathematical Biology 77 (2018), pp. 711–737,
  Corollary 3.16 (pp. 726–727), the original source of the Shannon bounds.
  https://doi.org/10.1007/s00285-018-1226-x
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Probability.DiversityStatisticsWanted

/-- **Number of values of the Gini–Simpson index.** For a natural number $N$, $\gamma(N)$ is the
number of distinct values of $a_1^2 + \dots + a_k^2$ over all finite sequences $(a_1, \dots, a_k)$
of natural numbers with $a_1 + \dots + a_k = N$.

For $N \ge 1$, the Gini–Simpson index of a sample of size $N$ with type counts $a_1, \dots, a_k$ is
$1 - \sum_i (a_i / N)^2$, so $\gamma(N)$ is the number of possible values of the Gini–Simpson index
across all samples of size $N$. -/
noncomputable def giniSimpsonCount (N : ℕ) : ℕ :=
  Set.ncard {s : ℕ | ∃ l : List ℕ, l.sum = N ∧
    (l.map (fun a => a ^ 2)).sum = s}

-- Passing to a partition forgets order and discards only zero parts.
private lemma setOf_sum_map_eq_range_partition {α β : Type*} [AddCommMonoid α]
    (N : ℕ) (f : ℕ → α) (hf : f 0 = 0) (g : α → β) :
    {v : β | ∃ l : List ℕ, l.sum = N ∧ g (l.map f).sum = v} =
      Set.range (fun p : Nat.Partition N => g (p.parts.map f).sum) := by
  have hfilter (l : Multiset ℕ) : ((l.filter (· ≠ 0)).map f).sum = (l.map f).sum := by
    induction l using Multiset.induction_on with
    | empty => rfl
    | cons a l ih =>
      by_cases ha : a = 0
      · simp [ha, hf, ih]
      · simp [ha, ih]
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl' : (l : Multiset ℕ).sum = N := (Multiset.sum_coe l).trans hl
    refine ⟨Nat.Partition.ofSums N l hl', ?_⟩
    simp only [Nat.Partition.ofSums_parts, hfilter, Multiset.map_coe, Multiset.sum_coe]
  · rintro ⟨p, rfl⟩
    obtain ⟨l, hl⟩ := Quotient.exists_rep p.parts
    change (l : Multiset ℕ) = p.parts at hl
    refine ⟨l, ?_, ?_⟩
    · rw [← Multiset.sum_coe, hl]
      exact p.parts_sum
    · rw [← Multiset.sum_coe, ← Multiset.map_coe, hl]

/-- **Gini–Simpson counts from integer partitions.** For every natural number `N`,
    `giniSimpsonCount N` counts the distinct squared-part sums of partitions of `N`, including
    the empty partition at `N = 0`. Only for `N > 0` does it count the possible Gini–Simpson
    index values of samples of size `N`. -/
theorem giniSimpsonCount_eq_ncard_range_partition (N : ℕ) :
    giniSimpsonCount N = Set.ncard (Set.range (fun p : Nat.Partition N =>
      (p.parts.map (fun a => a ^ 2)).sum)) := by
  exact congrArg Set.ncard (setOf_sum_map_eq_range_partition N (fun a => a ^ 2) (by simp) id)

private lemma sq_eq_add_twice_choose (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith only [ih]

-- The index counts unordered pairs belonging to the same type.
private lemma sum_sq_mem_image (l : List ℕ) :
    (l.map (fun a => a ^ 2)).sum ∈ (fun k => l.sum + 2 * k) '' Set.Iic (l.sum.choose 2) := by
  induction l with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | cons a l ih =>
    obtain ⟨k, hk, heq⟩ := ih
    change k ≤ l.sum.choose 2 at hk
    simp only [List.map_cons, List.sum_cons]
    refine ⟨a.choose 2 + k, ?_, ?_⟩
    · change a.choose 2 + k ≤ (a + l.sum).choose 2
      nlinarith only [hk, sq_eq_add_twice_choose a, sq_eq_add_twice_choose l.sum,
        sq_eq_add_twice_choose (a + l.sum), Nat.zero_le (a * l.sum)]
    · change a + l.sum + 2 * (a.choose 2 + k) = a ^ 2 + _
      rw [← heq, sq_eq_add_twice_choose a]
      ring

/-- **Upper bound on the number of Gini–Simpson values.** Let $\gamma(N)$ be the number of distinct
values of $a_1^2 + \dots + a_k^2$ over all finite sequences $(a_1, \dots, a_k)$ of natural numbers
with $a_1 + \dots + a_k = N$ (for $N \ge 1$, the number of possible values of the Gini–Simpson index
across samples of size $N$). Then for every natural number $N$,
$$\gamma(N) \le \tfrac{1}{2} N^2 - \tfrac{1}{2} N + 1.$$

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics",
Proposition 4. -/
theorem giniSimpsonCount_le (N : ℕ) :
    (giniSimpsonCount N : ℚ) ≤ (1 / 2) * N ^ 2 - (1 / 2) * N + 1 := by
  have hcount : giniSimpsonCount N ≤ N.choose 2 + 1 := by
    rw [giniSimpsonCount_eq_ncard_range_partition]
    calc
      _ ≤ ((fun k => N + 2 * k) '' Set.Iic (N.choose 2)).ncard := by
        apply Set.ncard_le_ncard _ ((Set.finite_Iic _).image _)
        rintro _ ⟨p, rfl⟩
        obtain ⟨l, hl⟩ := Quotient.exists_rep p.parts
        change (l : Multiset ℕ) = p.parts at hl
        have hs : l.sum = N := by rw [← Multiset.sum_coe, hl, p.parts_sum]
        simpa only [hs] using
          (show (p.parts.map (fun a => a ^ 2)).sum ∈
            (fun k => l.sum + 2 * k) '' Set.Iic (l.sum.choose 2) by
            rw [← hl, Multiset.map_coe, Multiset.sum_coe]
            exact sum_sq_mem_image l)
      _ ≤ (Set.Iic (N.choose 2)).ncard := Set.ncard_image_le
      _ = _ := Set.ncard_Iic_nat _
  calc
    (giniSimpsonCount N : ℚ) ≤ (N.choose 2 : ℚ) + 1 := by exact_mod_cast hcount
    _ = _ := by rw [Nat.cast_choose_two]; ring

/-- **Number of values of the Shannon index.** For a natural number $N$, $\sigma(N)$ is the number
of distinct real numbers $-\sum_{i=1}^{k} (a_i / N) \log (a_i / N)$ over all finite sequences $(a_1,
\dots, a_k)$ of natural numbers with $a_1 + \dots + a_k = N$, where a term with $a_i = 0$ counts as
$0$ (the convention $0 \log 0 = 0$).

For $N \ge 1$, this is the number of possible values of the Shannon index across all samples of size
$N$. -/
noncomputable def shannonCount (N : ℕ) : ℕ :=
  Set.ncard {v : ℝ | ∃ l : List ℕ, l.sum = N ∧
    v = -(l.map (fun a => ((a : ℝ) / N) * Real.log ((a : ℝ) / N))).sum}

/-- **Shannon counts from integer partitions.** For every natural number `N`, `shannonCount N`
    counts the distinct displayed sums over partitions of `N`. At `N = 0` the empty partition
    contributes the sum zero; only for `N > 0` do the sums give Shannon indices of samples. -/
theorem shannonCount_eq_ncard_range_partition (N : ℕ) :
    shannonCount N = Set.ncard (Set.range (fun p : Nat.Partition N =>
      -(p.parts.map (fun a : ℕ => (a / (N : ℝ)) * Real.log (a / (N : ℝ)))).sum)) := by
  unfold shannonCount
  congr 1
  rw [← setOf_sum_map_eq_range_partition N
    (fun a : ℕ => (a / (N : ℝ)) * Real.log (a / (N : ℝ))) (by simp) Neg.neg]
  ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  change v = -((l.flatMap (fun a : ℕ => [(a : ℝ)])).map
    (fun a => (a / N) * Real.log (a / N))).sum ↔ _
  rw [← List.map_eq_flatMap, List.map_map]
  exact eq_comm

/-- **Upper bound on the number of Shannon values.** Let $\sigma(N)$ be the number of distinct real
numbers $-\sum_{i=1}^{k} (a_i / N) \log (a_i / N)$ over all finite sequences $(a_1, \dots, a_k)$ of
natural numbers with $a_1 + \dots + a_k = N$, where a term with $a_i = 0$ counts as $0$ (for $N \ge
1$, the number of possible values of the Shannon index across samples of size $N$). Then for every
natural number $N \ge 1$,
$$\sigma(N) \le \exp\left(\pi \sqrt{2/3} \sqrt{N}\right).$$

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics",
Proposition 8. -/
theorem shannonCount_le (N : ℕ) (hN : 1 ≤ N) :
    (shannonCount N : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt N) := by
  -- The partition bound also covers zero; retain the source's positive-size hypothesis.
  have _ := hN
  have hcount : shannonCount N ≤ Fintype.card (Nat.Partition N) := by
    rw [shannonCount_eq_ncard_range_partition, ← Set.image_univ, ← Nat.card_eq_fintype_card,
      ← Set.ncard_univ]
    exact Set.ncard_image_le
  exact (Nat.cast_le.mpr hcount).trans (Nat.Partition.card_le_exp N)

/-- `M_min(J) = (1 + √((⌈J⁻¹⌉ J - 1) / (⌈J⁻¹⌉ - 1))) / ⌈J⁻¹⌉`,
the lower bound for the maximal cell probability given
`J = ∑ p_i^2`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (1) (`M_min`). -/
noncomputable def diversityMmin (J : ℝ) : ℝ :=
  (1 + Real.sqrt (((⌈J⁻¹⌉ : ℝ) * J - 1) / ((⌈J⁻¹⌉ : ℝ) - 1))) / (⌈J⁻¹⌉ : ℝ)

/-- `M_max(J) = (1 + √((I J - 1)(I - 1))) / I`, the upper
bound for the maximal cell probability given `J = ∑ p_i^2`
over `I` cells.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (2) (`M_max`). -/
noncomputable def diversityMmax (I : ℕ) (J : ℝ) : ℝ :=
  (1 + Real.sqrt (((I : ℝ) * J - 1) * ((I : ℝ) - 1))) / I

/-- `S_min(M) = ⌊M⁻¹⌋ M log(1/M) + (1 - ⌊M⁻¹⌋ M) log(1 / (1 - ⌊M⁻¹⌋ M))`,
the lower bound for the Shannon index given the maximal
cell probability `M`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (3) (`S_min`), with the argument of the second
logarithm `1 / (1 - ⌊M⁻¹⌋ M)` as in Proposition 2 (Eq. (3)
misplaces a floor bracket). -/
noncomputable def diversitySmin (M : ℝ) : ℝ :=
  (⌊M⁻¹⌋ : ℝ) * M * Real.log (1 / M) +
    (1 - (⌊M⁻¹⌋ : ℝ) * M) * Real.log (1 / (1 - (⌊M⁻¹⌋ : ℝ) * M))

/-- `S_max(M) = M log(1/M) + (1 - M) log((I - 1) / (1 - M))`,
the upper bound for the Shannon index given the maximal
cell probability `M` over `I` cells.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (4) (`S_max`). -/
noncomputable def diversitySmax (I : ℕ) (M : ℝ) : ℝ :=
  M * Real.log (1 / M) + (1 - M) * Real.log (((I : ℝ) - 1) / (1 - M))

/-- Characteristic value: `M_min(1) = 1`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (1). -/
theorem diversityMmin_one : diversityMmin 1 = 1 := by
  simp [diversityMmin]

/-- Characteristic value: `M_max(1) = 1` for `I ≥ 1` cells.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (2). -/
theorem diversityMmax_one {I : ℕ} (hI : 1 ≤ I) : diversityMmax I 1 = 1 := by
  have hI' : (1 : ℝ) ≤ I := by exact_mod_cast hI
  have h : Real.sqrt (((I : ℝ) * 1 - 1) * ((I : ℝ) - 1)) = (I : ℝ) - 1 := by
    rw [mul_one]
    exact Real.sqrt_mul_self (by linarith)
  rw [diversityMmax, h]
  field_simp
  ring

/-- Characteristic value: `S_min(1) = 0`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (3). -/
theorem diversitySmin_one : diversitySmin 1 = 0 := by
  simp [diversitySmin]

/-- Characteristic value: `S_max(1) = 0`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Eq. (4). -/
theorem diversitySmax_one (I : ℕ) : diversitySmax I 1 = 0 := by
  simp [diversitySmax]

open Real in
private lemma negMulLog_add_le_of_sum_eq {a b x y : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hay : a ≤ y) (hs : a + b = x + y) :
    negMulLog a + negMulLog b ≤ negMulLog x + negMulLog y := by
  by_cases hab : a = b
  · have hx : x = a := by linarith
    have hy : y = a := by linarith
    simp [← hab, hx, hy]
  have hden : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (by linarith) hab)
  let u := (b - x) / (b - a)
  let v := (x - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (by linarith) hden.le
  have hv : 0 ≤ v := div_nonneg (by linarith) hden.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    rw [← add_div, div_eq_iff hden.ne']
    ring
  have hx : u * a + v * b = x := by
    dsimp [u, v]
    field_simp
    ring
  have hy : v * a + u * b = y := by
    dsimp [u, v]
    field_simp
    linear_combination (b - x - a + x) * hs
  have hb : 0 ≤ b := by linarith
  have hx' := concaveOn_negMulLog.2 (x := a) (y := b) ha hb hu hv huv
  have hy' := concaveOn_negMulLog.2 (x := a) (y := b) ha hb hv hu (add_comm v u ▸ huv)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hx] at hx'
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hy] at hy'
  linear_combination hx' + hy' - (negMulLog a + negMulLog b) * huv

-- After packing each new cell there are q full cells and at most one partial cell.
open Real in
private lemma exists_packed_entropy {ι : Type*} (s : Finset ι) {p : ι → ℝ} {M : ℝ}
    (hM : 0 < M) (hp : ∀ i ∈ s, p i ∈ Set.Icc 0 M) :
    ∃ (q : ℕ) (r : ℝ), 0 ≤ r ∧ r < M ∧
      (q : ℝ) * M + r = ∑ i ∈ s, p i ∧
      (q : ℝ) * negMulLog M + negMulLog r ≤ ∑ i ∈ s, negMulLog (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, hM, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q, r, hr0, hrM, hsum, hS⟩ := ih fun j hj => hp j (Finset.mem_insert_of_mem hj)
    obtain ⟨hi0, hiM⟩ := hp i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    by_cases h : p i + r < M
    · have hc := negMulLog_add_le_of_sum_eq (b := p i + r) le_rfl hi0 hr0 (by ring)
      rw [negMulLog_zero, zero_add] at hc
      exact ⟨q, p i + r, add_nonneg hi0 hr0, h, by linarith, by linarith⟩
    · have ha : 0 ≤ p i + r - M := by linarith
      have hc := negMulLog_add_le_of_sum_eq (b := M) ha
        (show p i + r - M ≤ p i by linarith) (show p i + r - M ≤ r by linarith) (by ring)
      refine ⟨q + 1, p i + r - M, ha, by linarith, ?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith

/-- **The lower Shannon bound for a packed distribution.** Let `M > 0` and let `q` be a
    natural number. If `0 ≤ r < M` and `q * M + r = 1`, then `S_min(M)` is the entropy of
    `q` cells of mass `M` and one remainder cell of mass `r`. -/
theorem diversitySmin_eq_of_mul_add {M r : ℝ} {q : ℕ} (hM : 0 < M) (hr0 : 0 ≤ r)
    (hrM : r < M) (hs : (q : ℝ) * M + r = 1) :
    diversitySmin M = (q : ℝ) * Real.negMulLog M + Real.negMulLog r := by
  have hq : ⌊M⁻¹⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, ← one_div]
    exact ⟨(le_div_iff₀ hM).2 (by linarith), (div_lt_iff₀ hM).2 (by linarith)⟩
  have hr : 1 - (q : ℝ) * M = r := by linarith
  rw [diversitySmin, hq, Int.cast_natCast, hr]
  simp only [one_div, Real.log_inv, Real.negMulLog_def]
  ring

/-- **The upper Shannon formula as a sum over an equal tail.** For `I ≥ 2` and any real `M`,
    `S_max(M)` equals the displayed sum of `negMulLog` values. When `1 / I ≤ M ≤ 1`, this
    is the entropy of a probability vector of maximum mass `M`: one cell has mass `M` and
    the other `I - 1` cells share mass `1 - M` equally. -/
theorem diversitySmax_eq_negMulLog_add {I : ℕ} (hI : 2 ≤ I) (M : ℝ) :
    diversitySmax I M = Real.negMulLog M +
      ((I : ℝ) - 1) * Real.negMulLog ((1 - M) / ((I : ℝ) - 1)) := by
  have hI' : (2 : ℝ) ≤ I := by exact_mod_cast hI
  have hne : (I : ℝ) - 1 ≠ 0 := by linarith
  rw [diversitySmax, one_div, Real.log_inv, ← inv_div (1 - M), Real.log_inv, Real.negMulLog_def]
  simp only [neg_mul, mul_neg]
  congr 1
  have htail : ((I : ℝ) - 1) * ((1 - M) / ((I : ℝ) - 1)) = 1 - M := by
    rw [mul_comm, div_mul_cancel₀ _ hne]
  rw [← mul_assoc, htail]

/-- **Proposition 2** (quoted from Aw and Rosenberg,
Cor. 3.16): for a probability vector `p` on `I ≥ 2` cells
with at least two nonzero entries, `M = max p_i` and Shannon
index `S = -∑ p_i log p_i`, `S_min(M) ≤ S ≤ S_max(M)`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Proposition 2 (`jis-2026-26.1.5-prop-2`). `0 log 0 = 0`
matches `Real.log 0 = 0`. -/
theorem diversitySmin_le_shannon_le_diversitySmax {I : ℕ} (hI : 2 ≤ I) (p : Fin I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp2 : ∃ i j, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0)
    (M : ℝ) (hM : IsGreatest (Set.range p) M) :
    diversitySmin M ≤ -∑ i, p i * Real.log (p i) ∧
      -∑ i, p i * Real.log (p i) ≤ diversitySmax I M := by
  have hcap (i : Fin I) : p i ≤ M := hM.2 (Set.mem_range_self i)
  obtain ⟨i, j, hij, hi0, hj0⟩ := hp2
  have hMpos : 0 < M := (lt_of_le_of_ne (hp0 i) hi0.symm).trans_le (hcap i)
  have hS : -∑ i, p i * Real.log (p i) = ∑ i, Real.negMulLog (p i) := by
    simp only [Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
  rw [hS]
  constructor
  · obtain ⟨q, r, hr0, hrM, hm, hq⟩ := exists_packed_entropy Finset.univ hMpos
      (fun i _ => ⟨hp0 i, hcap i⟩)
    rw [hp1] at hm
    rwa [diversitySmin_eq_of_mul_add hMpos hr0 hrM hm]
  obtain ⟨k, hk⟩ := hM.1
  let s := Finset.univ.erase k
  let n : ℝ := s.card
  have hn_eq : n = (I : ℝ) - 1 := by
    simp [n, s, Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ I)]
  have hn : 0 < n := by
    have hI' : (2 : ℝ) ≤ I := by exact_mod_cast hI
    linarith
  have htail : ∑ i ∈ s, p i = 1 - M := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
    rw [hk, hp1] at h
    exact eq_sub_of_add_eq' h
  have hw : ∑ _i ∈ s, n⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => n⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr hn.le) hw (fun i _ => hp0 i)
  simp only [smul_eq_mul, ← Finset.mul_sum, htail] at hJ
  have hbound : ∑ i ∈ s, Real.negMulLog (p i) ≤ n * Real.negMulLog ((1 - M) / n) := by
    simp only [← div_eq_inv_mul, div_le_iff₀ hn, mul_comm _ n] at hJ
    exact hJ
  rw [diversitySmax_eq_negMulLog_add hI, ← hn_eq, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ k), hk]
  exact add_le_add le_rfl hbound

end MathlibExt.Probability.DiversityStatisticsWanted
