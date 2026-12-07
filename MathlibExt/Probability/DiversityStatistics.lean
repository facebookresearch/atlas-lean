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
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Convex.GreedyMajorization
import MathlibExt.Combinatorics.Enumerative.Partition.ExponentialUpperBound

/-!
# Counts and bounds for diversity statistics

For type counts with total `N`, the sum of their squares is `N + 2 * k`, where `k` counts
pairs of observations of the same type. There are at most `N.choose 2` such pairs.

For a probability vector, the sum of squares bounds its largest entry from both sides.
The lower bound on the maximum inverts the packed-vector bound for the sum of squares;
the upper bound follows from Cauchy–Schwarz on the remaining entries.

For a probability vector on at least two cells with at least two nonzero masses, the
lower Shannon bound follows from `ConvexOn.sum_le_mul_add_of_sum_eq` applied to $x \log x$:
packing mass into cells at the cap leaves at most one partial cell. For the upper bound,
Jensen's inequality averages the masses other than one attaining the maximum.

## References

* Bradley K. Moon and Noah A. Rosenberg, *Integer Sequences for Diversity Statistics*,
  Journal of Integer Sequences 29 (2026), Article 26.1.5, pp. 1–14,
  Propositions 1–2 (p. 3) and equations (1)–(4).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Rosenberg/rosen5.pdf
* Alan J. Aw and Noah A. Rosenberg, *Bounding measures of genetic similarity and diversity
  using majorization*, Journal of Mathematical Biology 77 (2018), pp. 711–737,
  Corollary 3.16 (pp. 726–727), the original source of the Shannon bounds.
  https://doi.org/10.1007/s00285-018-1226-x
* `MathlibExt.InformationTheory.RankedEntropyBounds` gives the bounds for decreasingly ordered
  vectors, with the lower bound in ceiling form and with additional equality cases.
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
    calc
      giniSimpsonCount N ≤ ((fun k => N + 2 * k) '' Set.Iic (N.choose 2)).ncard := by
        apply Set.ncard_le_ncard _ ((Set.finite_Iic _).image _)
        rintro s ⟨l, rfl, rfl⟩
        exact sum_sq_mem_image l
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
  let term (a : ℕ) : ℝ := ((a : ℝ) / N) * Real.log ((a : ℝ) / N)
  let value (p : Nat.Partition N) : ℝ := -(p.parts.map term).sum
  have hcount : shannonCount N ≤ Fintype.card (Nat.Partition N) := by
    calc
      shannonCount N ≤ (Set.range value).ncard := by
        refine Set.ncard_le_ncard ?_ (Set.finite_range value)
        rintro _ ⟨l, hl, rfl⟩
        -- `ofSums` forgets the order and discards zeros, which contribute nothing.
        refine ⟨Nat.Partition.ofSums N l (by simpa only [Multiset.sum_coe] using hl), ?_⟩
        change -(((l : Multiset ℕ).filter (· ≠ 0)).map term).sum =
          -((l.flatMap (fun a : ℕ => [(a : ℝ)])).map (fun a => (a / N) * Real.log (a / N))).sum
        rw [← List.map_eq_flatMap, List.map_map]
        simp only [Multiset.filter_coe, Multiset.map_coe, Multiset.sum_coe, neg_inj]
        change ((l.filter (· ≠ 0)).map term).sum = (l.map term).sum
        simp only [ne_eq, decide_not]
        clear hl
        have hterm0 : term 0 = 0 := by simp [term]
        induction l with
        | nil => rfl
        | cons a l ih =>
          by_cases ha : a = 0
          · subst a
            simp [ih, hterm0]
          · simp [ha, ih]
      _ ≤ (Set.univ : Set (Nat.Partition N)).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le
      _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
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

-- Apply Cauchy–Schwarz to all coordinates except one attaining the maximum.
private lemma le_diversityMmax_of_sum_eq {I : ℕ} (hI : 2 ≤ I) (p : Fin I → ℝ)
    (hp1 : ∑ i, p i = 1) (k : Fin I) : p k ≤ diversityMmax I (∑ i, p i ^ 2) := by
  let s := Finset.univ.erase k
  have hcard : (s.card : ℝ) = I - 1 := by
    simp [s, Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ I)]
  have htail (f : Fin I → ℝ) : ∑ i ∈ s, f i = (∑ i, f i) - f k :=
    eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k))
  have hcs : (∑ i ∈ s, p i) ^ 2 ≤ s.card * ∑ i ∈ s, p i ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) p
  rw [hcard, htail, hp1, htail] at hcs
  have hIpos : 0 < (I : ℝ) := by exact_mod_cast (show 0 < I by omega)
  rw [diversityMmax, le_div_iff₀ hIpos]
  have hs : (I : ℝ) * p k - 1 ≤ Real.sqrt ((I * (∑ i, p i ^ 2) - 1) * (I - 1)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_le_mul_of_nonneg_left hcs hIpos.le]
  nlinarith only [hs]

-- When q copies of M fit, pack them and the remainder. When they overfill,
-- the simpler estimate J ≤ M already bounds J by q M² alone.
private lemma sum_sq_le_packed {I q : ℕ} {p : Fin I → ℝ} {M : ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 M) (hp1 : ∑ i, p i = 1)
    (hJM : ∑ i, p i ^ 2 ≤ M) (hq : 1 ≤ ((q : ℝ) + 1) * M) :
    ∑ i, p i ^ 2 ≤ q * M ^ 2 + (1 - q * M) ^ 2 := by
  rcases le_or_gt ((q : ℝ) * M) 1 with hfit | hover
  · have hf : ConvexOn ℝ (Set.Icc 0 M) fun x : ℝ => x ^ 2 :=
      (convexOn_pow 2).subset Set.Icc_subset_Ici_self (convex_Icc 0 M)
    exact hf.sum_le_mul_add_of_sum_eq (by simp) (fun i _ => hp i)
      ⟨sub_nonneg.mpr hfit, by nlinarith only [hq]⟩
      (by rw [hp1]; ring)
  · have hM : 0 ≤ M := (Finset.sum_nonneg fun i _ => sq_nonneg (p i)).trans hJM
    nlinarith only [hJM, mul_le_mul_of_nonneg_right hover.le hM, sq_nonneg (1 - q * M)]

-- Put q = ⌈1/J⌉ - 1. Since (q+1)J ≥ 1 and J ≤ M, the larger root is the
-- relevant one when we invert the packed-square inequality.
private lemma diversityMmin_le_of_sum_sq {I : ℕ} {p : Fin I → ℝ} {M : ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 M) (hp1 : ∑ i, p i = 1)
    (hJ0 : 0 < ∑ i, p i ^ 2) (hJM : ∑ i, p i ^ 2 ≤ M) (hM1 : M < 1) :
    diversityMmin (∑ i, p i ^ 2) ≤ M := by
  set J := ∑ i, p i ^ 2
  have hinv : 1 < J⁻¹ := one_lt_inv_iff₀.mpr ⟨hJ0, hJM.trans_lt hM1⟩
  have hc : 1 < ⌈J⁻¹⌉ := Int.lt_ceil.mpr (by simpa using hinv)
  let q := (⌈J⁻¹⌉ - 1).toNat
  have hcast : (q : ℝ) = (⌈J⁻¹⌉ : ℝ) - 1 := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ ⌈J⁻¹⌉ - 1))
  have hq : 0 < (q : ℝ) := by rw [hcast]; exact sub_pos.mpr (by exact_mod_cast hc)
  have he : (⌈J⁻¹⌉ : ℝ) = q + 1 := by linarith only [hcast]
  have hcount : 1 ≤ ((q : ℝ) + 1) * M := by
    have h : 1 / J ≤ (q : ℝ) + 1 := by rw [one_div, ← he]; exact Int.le_ceil _
    exact ((div_le_iff₀ hJ0).mp h).trans (mul_le_mul_of_nonneg_left hJM (by positivity))
  have hpack : J ≤ q * M ^ 2 + (1 - q * M) ^ 2 := sum_sq_le_packed hp hp1 hJM hcount
  rw [diversityMmin, he, add_sub_cancel_right, div_le_iff₀ (by positivity)]
  have hr : Real.sqrt ((((q : ℝ) + 1) * J - 1) / q) ≤ (q + 1) * M - 1 := by
    apply (Real.sqrt_le_left (sub_nonneg.mpr hcount)).mpr
    rw [div_le_iff₀ hq]
    nlinarith only [mul_le_mul_of_nonneg_left hpack (show 0 ≤ (q : ℝ) + 1 by positivity)]
  nlinarith only [hr]

/-- **Proposition 1** (quoted from Rosenberg, Thm. 2.7): for a
probability vector `p` on `I ≥ 2` cells with at least two
nonzero entries, `J = ∑ p_i^2` and `M = max p_i`,
`M_min(J) ≤ M ≤ M_max(J)`.

Source: Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", Journal of
Integer Sequences 29 (2026), Article 26.1.5, Proposition 1 (`jis-2026-26.1.5-prop-1`). `M` is any
greatest value of `p`. -/
theorem diversityMmin_le_max_le_diversityMmax {I : ℕ} (hI : 2 ≤ I) (p : Fin I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp2 : ∃ i j, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0)
    (M : ℝ) (hM : IsGreatest (Set.range p) M) :
    diversityMmin (∑ i, p i ^ 2) ≤ M ∧ M ≤ diversityMmax I (∑ i, p i ^ 2) := by
  have hcap (i : Fin I) : p i ≤ M := hM.2 (Set.mem_range_self i)
  obtain ⟨k, hk⟩ := hM.1
  obtain ⟨i, j, hij, hi, hj⟩ := hp2
  have hJ0 : 0 < ∑ t, p t ^ 2 :=
    Finset.sum_pos' (fun t _ => sq_nonneg (p t)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hM1 : M < 1 := by
    obtain ⟨t, htk, ht⟩ : ∃ t, t ≠ k ∧ p t ≠ 0 := by
      by_cases h : i = k
      · exact ⟨j, h ▸ hij.symm, hj⟩
      · exact ⟨i, h, hi⟩
    rw [← hk, ← hp1]
    exact Finset.single_lt_sum htk (Finset.mem_univ k) (Finset.mem_univ t)
      (lt_of_le_of_ne (hp0 t) ht.symm) (fun u _ _ => hp0 u)
  have hJM : ∑ t, p t ^ 2 ≤ M := calc
    ∑ t, p t ^ 2 ≤ ∑ t, p t * M := Finset.sum_le_sum fun t _ => by
      simpa only [sq] using mul_le_mul_of_nonneg_left (hcap t) (hp0 t)
    _ = M := by rw [← Finset.sum_mul, hp1, one_mul]
  exact ⟨diversityMmin_le_of_sum_sq (fun t => ⟨hp0 t, hcap t⟩) hp1 hJ0 hJM hM1,
    hk ▸ le_diversityMmax_of_sum_eq hI p hp1 k⟩

/-- **The lower Shannon bound for a packed distribution.** Let `q` be a natural number.
If `0 ≤ r < M` and `q * M + r = 1`, then `S_min(M)` is the entropy of `q` cells of mass `M`
and one remainder cell of mass `r`. -/
theorem diversitySmin_eq_of_mul_add {M r : ℝ} {q : ℕ} (hr0 : 0 ≤ r) (hrM : r < M)
    (hs : (q : ℝ) * M + r = 1) :
    diversitySmin M = (q : ℝ) * Real.negMulLog M + Real.negMulLog r := by
  have hM : 0 < M := hr0.trans_lt hrM
  have hq : ⌊M⁻¹⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, ← one_div]
    exact ⟨(le_div_iff₀ hM).2 (by linarith), (div_lt_iff₀ hM).2 (by linarith)⟩
  have hr : 1 - (q : ℝ) * M = r := by linarith
  rw [diversitySmin, hq, Int.cast_natCast, hr]
  simp only [one_div, Real.log_inv, Real.negMulLog_def]
  ring

/-- **The upper Shannon formula as a sum over an equal tail.** For $I \ge 2$ and every real $M$,

$$S_{\max}(I,M) = h(M) + (I-1)h\left(\frac{1-M}{I-1}\right),$$

where $h(x) = -x\log x$. When $1/I \le M \le 1$, this is the entropy of a probability vector
of maximum mass $M$: one cell has mass $M$ and the other $I-1$ cells share $1-M$ equally. -/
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
  · let q : ℕ := ⌊1 / M⌋₊
    let r : ℝ := 1 - (q : ℝ) * M
    have hqle : (q : ℝ) ≤ 1 / M := Nat.floor_le (by positivity)
    have hqlt : 1 / M < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr0 : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hMpos).mp hqle)
    have hrM : r < M := by
      dsimp only [r]
      nlinarith only [(div_lt_iff₀ hMpos).mp hqlt]
    have hsum : (q : ℝ) * M + r = 1 := by dsimp only [r]; ring
    have hconv : ConvexOn ℝ (Set.Icc 0 M) fun y : ℝ => y * Real.log y :=
      Real.convexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 M)
    have hgreedy := hconv.sum_le_mul_add_of_sum_eq (s := Finset.univ) (x := p) (by simp)
      (fun j _ => ⟨hp0 j, hcap j⟩) ⟨hr0, hrM.le⟩ (hp1.trans hsum.symm)
    rw [diversitySmin_eq_of_mul_add hr0 hrM hsum]
    simp only [Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
    linarith only [hgreedy]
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
