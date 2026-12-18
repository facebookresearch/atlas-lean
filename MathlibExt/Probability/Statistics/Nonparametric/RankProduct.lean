/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# Null distribution of the rank product and its integral bounds

Rank each of `n ≥ 1` molecules in each of `k` experiments. Under the null hypothesis the ranks
`R i`, `i : Fin k`, are independent and uniform on `{1, …, n}`, and the rank product is
`R 0 * R 1 * ⋯ * R (k - 1)`. The count

`G_k(ρ) = count n k ρ = #{r ∈ {1, …, n}^k | r 0 * r 1 * ⋯ * r (k - 1) ≤ ρ}`

gives the null probability `G_k(ρ) / n ^ k` that the rank product is at most `ρ`
(`measure_prod_le_of_iIndepFun`, and `measure_pi_uniformOn_prod_le` for the product law).
It is `0` for `ρ < 1` and `n ^ k` for `ρ ≥ n ^ k`, and it satisfies the recursion over the number
of experiments `G_{k+1}(ρ) = ∑_{r=1}^n G_k(ρ / r)` (`count_succ`, `count_succ_eq_add`).

As `r ↦ G_k(ρ / r)` is antitone, comparing the sum with an integral bounds `G_k` by the integral
recursions `upperBound` and `lowerBound`, `lowerBound n k ρ ≤ G_k(ρ) ≤ upperBound n k ρ` for every
`ρ ≥ 0` (`lowerBound_le_count`, `count_le_upperBound`):

* `upperBound n (k + 1) ρ = upperBound n k ρ + ∫ r in 1..min ρ n, upperBound n k (ρ / r)`;
* `lowerBound n (k + 1) ρ = lowerBound n k (ρ / n) + ∫ r in 1..min ρ n, lowerBound n k (ρ / r)`;

both starting from `ρ ↦ if 1 ≤ ρ then 1 else 0`. For `f r = G_k(ρ / r)` and `ρ ≥ 1` the
comparison reads `f n + ∫_1^n f ≤ ∑_{r=1}^n f r ≤ f 1 + ∫_1^n f`, and `f` vanishes on `(ρ, n]`, so
`∫_1^n f = ∫_1^{min ρ n} f`.

Heskes, Eisinga and Breitling's lower recursion (their Eq (3)) has
`lowerBound n k (max 1 (ρ / n))` in place of `lowerBound n k (ρ / n)`. It is not a lower bound:
already for `k = 1` it gives `min ρ n` for `ρ ≥ 1`, above `G_1(ρ) = ⌊ρ⌋₊` at every non-integer
`ρ ∈ (1, n)`, and for `n = 2`, `k = 2` and the integer `ρ = 3` it gives
`5 / 2 + 3 log (4 / 3) > 3 = G_2(3)` (tests in `MathlibExtTest`). Its boundary term
`max 1 (ρ / n)` reads off the last term of the sum at `r = min ρ n`, which is a term of the sum
only when `min ρ n` is an integer.

## Main result

* `count_null_recursion_integral_bounds`

## References

* T. Heskes, R. Eisinga, R. Breitling, *A fast algorithm for determining bounds and accurate
  approximate p-values of the rank product statistic for replicate experiments*,
  BMC Bioinformatics 15 (2014), 367, Methods, Eq (1) and Theorem 1 (proof in Additional file 1),
  <https://doi.org/10.1186/s12859-014-0367-1>.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.Statistics.RankProduct

/-- **Rank product count.** For natural numbers $n$ and $k$ and real $\rho$,
$$G_k(\rho) = \sum_{r_1=1}^{n} \sum_{r_2=1}^{n} \cdots \sum_{r_k=1}^{n}
\Theta(\rho - r_1 r_2 \cdots r_k), \qquad \Theta(x) = \mathbf 1[x \ge 0],$$
the number of rank vectors $(r_1, \dots, r_k) \in \{1, \dots, n\}^k$ whose rank product
$r_1 r_2 \cdots r_k$ is at most $\rho$. For $k = 0$ the only rank vector is the empty one, whose
rank product is $1$. -/
noncomputable def count (n k : ℕ) (ρ : ℝ) : ℕ :=
  #{r ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 n) | ((∏ i, r i : ℕ) : ℝ) ≤ ρ}

/-- **Upper integral recursion for the rank product count.** For a natural number $n$, the
functions $\overline G_k : \mathbb R \to \mathbb R$, $k \ge 0$, are defined by
$\overline G_0(\rho) = 1$ for $\rho \ge 1$, $\overline G_0(\rho) = 0$ for $\rho < 1$, and
$$\overline G_{k+1}(\rho) = \overline G_k(\rho) +
\int_1^{\min(\rho, n)} \overline G_k(\rho/r)\,dr,$$
where the integral is oriented, $-\int_{\min(\rho, n)}^1$ when $\min(\rho, n) < 1$, and is $0$ when
the integrand is not integrable. This is the recursion (2) of Heskes, Eisinga and Breitling,
BMC Bioinformatics 15 (2014) 367. -/
noncomputable def upperBound (n : ℕ) : ℕ → ℝ → ℝ
  | 0, ρ => if 1 ≤ ρ then 1 else 0
  | k + 1, ρ => upperBound n k ρ + ∫ r in (1 : ℝ)..min ρ n, upperBound n k (ρ / r)

/-- **Lower integral recursion for the rank product count.** For a natural number $n$, the
functions $\underline G_k : \mathbb R \to \mathbb R$, $k \ge 0$, are defined by
$\underline G_0(\rho) = 1$ for $\rho \ge 1$, $\underline G_0(\rho) = 0$ for $\rho < 1$, and
$$\underline G_{k+1}(\rho) = \underline G_k(\rho/n) +
\int_1^{\min(\rho, n)} \underline G_k(\rho/r)\,dr,$$
where the integral is oriented, $-\int_{\min(\rho, n)}^1$ when $\min(\rho, n) < 1$, and is $0$ when
the integrand is not integrable. The recursion (3) of Heskes, Eisinga and Breitling,
BMC Bioinformatics 15 (2014) 367, has $\underline G_k(\max(1, \rho/n))$ in place of
$\underline G_k(\rho/n)$. -/
noncomputable def lowerBound (n : ℕ) : ℕ → ℝ → ℝ
  | 0, ρ => if 1 ≤ ρ then 1 else 0
  | k + 1, ρ => lowerBound n k (ρ / n) + ∫ r in (1 : ℝ)..min ρ n, lowerBound n k (ρ / r)

theorem upperBound_zero (n : ℕ) (ρ : ℝ) : upperBound n 0 ρ = if 1 ≤ ρ then 1 else 0 := rfl

theorem upperBound_succ (n k : ℕ) (ρ : ℝ) :
    upperBound n (k + 1) ρ =
      upperBound n k ρ + ∫ r in (1 : ℝ)..min ρ n, upperBound n k (ρ / r) :=
  rfl

theorem lowerBound_zero (n : ℕ) (ρ : ℝ) : lowerBound n 0 ρ = if 1 ≤ ρ then 1 else 0 := rfl

theorem lowerBound_succ (n k : ℕ) (ρ : ℝ) :
    lowerBound n (k + 1) ρ =
      lowerBound n k (ρ / n) + ∫ r in (1 : ℝ)..min ρ n, lowerBound n k (ρ / r) :=
  rfl

/-! ### The count -/

-- Splitting off the first coordinate of a tuple in `s ^ (k + 1)`.
private lemma card_filter_piFinset_succ {β : Type*} (s : Finset β) (k : ℕ)
    (Q : (Fin (k + 1) → β) → Prop) [DecidablePred Q] :
    #{r ∈ Fintype.piFinset (fun _ : Fin (k + 1) => s) | Q r} =
      ∑ a ∈ s, #{t ∈ Fintype.piFinset (fun _ : Fin k => s) | Q (Fin.cons a t)} := by
  classical
  rw [← card_map (Fin.consEquiv fun _ : Fin (k + 1) => β).symm.toEmbedding]
  have hmap : ({r ∈ Fintype.piFinset (fun _ : Fin (k + 1) => s) | Q r}).map
      (Fin.consEquiv fun _ : Fin (k + 1) => β).symm.toEmbedding =
      {p ∈ s ×ˢ Fintype.piFinset (fun _ : Fin k => s) | Q (Fin.cons p.1 p.2)} := by
    ext ⟨a, t⟩
    simp only [mem_map_equiv, Equiv.symm_symm, mem_filter, Fintype.mem_piFinset, mem_product,
      Fin.forall_fin_succ]
    simp [Fin.consEquiv]
  rw [hmap, card_filter, sum_product]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

-- The empty rank vector has product `1`.
theorem count_zero (n : ℕ) (ρ : ℝ) : (count n 0 ρ : ℝ) = if 1 ≤ ρ then 1 else 0 := by
  unfold count
  split_ifs with h <;> simp [h]

-- The count depends on `ρ ≥ 0` only through `⌊ρ⌋₊`.
theorem count_of_nonneg (n k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    count n k ρ = #{r ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 n) | ∏ i, r i ≤ ⌊ρ⌋₊} := by
  unfold count
  congr 1
  exact filter_congr fun r _ => (Nat.le_floor_iff hρ).symm

theorem count_mono (n k : ℕ) : Monotone (count n k) := by
  intro ρ ρ' h
  unfold count
  exact card_le_card (monotone_filter_right _ fun r _ hr => hr.trans h)

theorem count_cast_mono (n k : ℕ) : Monotone fun ρ => (count n k ρ : ℝ) :=
  Nat.mono_cast.comp (count_mono n k)

theorem count_eq_zero_of_lt_one (n k : ℕ) {ρ : ℝ} (hρ : ρ < 1) : count n k ρ = 0 := by
  unfold count
  rw [card_eq_zero, filter_eq_empty_iff]
  intro r hr hle
  have hpos : 1 ≤ ∏ i, r i :=
    Finset.one_le_prod fun i _ => (mem_Icc.1 (Fintype.mem_piFinset.1 hr i)).1
  have : (1 : ℝ) ≤ ((∏ i, r i : ℕ) : ℝ) := by exact_mod_cast hpos
  linarith

theorem count_eq_pow_of_le (n k : ℕ) {ρ : ℝ} (hρ : (n : ℝ) ^ k ≤ ρ) : count n k ρ = n ^ k := by
  unfold count
  rw [filter_true_of_mem, Fintype.card_piFinset]
  · simp
  intro r hr
  have hle : ∏ i, r i ≤ n ^ k := by
    calc ∏ i, r i ≤ ∏ _i : Fin k, n :=
          Finset.prod_le_prod fun i _ => (mem_Icc.1 (Fintype.mem_piFinset.1 hr i)).2
      _ = n ^ k := by simp
  have : ((∏ i, r i : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hle
  linarith

theorem count_succ (n k : ℕ) (ρ : ℝ) :
    count n (k + 1) ρ = ∑ r ∈ Icc 1 n, count n k (ρ / r) := by
  unfold count
  rw [card_filter_piFinset_succ]
  refine sum_congr rfl fun a ha => ?_
  have ha : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.1 ha).1
  congr 1
  refine filter_congr fun t _ => ?_
  rw [Fin.prod_cons, Nat.cast_mul, le_div_iff₀ ha, mul_comm]

theorem count_succ_eq_add (n k : ℕ) (hn : 1 ≤ n) (ρ : ℝ) :
    count n (k + 1) ρ =
      count n k ρ + ∑ r ∈ Icc 2 n with ((r : ℕ) : ℝ) ≤ ρ, count n k (ρ / r) := by
  rw [count_succ, ← insert_Icc_add_one_left_eq_Icc hn, sum_insert (by simp)]
  simp only [Nat.cast_one, div_one, Nat.reduceAdd]
  congr 1
  refine (sum_filter_of_ne fun r hr hne => ?_).symm
  by_contra hlt
  have hr0 : (0 : ℝ) < r := by
    have := (mem_Icc.1 hr).1
    exact_mod_cast (by omega : 0 < r)
  exact hne (count_eq_zero_of_lt_one n k ((div_lt_one hr0).2 (not_le.1 hlt)))

/-! ### The integral recursions -/

private lemma antitoneOn_comp_div {F : ℝ → ℝ} (hF : MonotoneOn F (Set.Ici 0)) {c : ℝ}
    (hc : 0 ≤ c) : AntitoneOn (fun r => F (c / r)) (Set.Ioi 0) := by
  intro r hr r' hr' hrr'
  exact hF (div_nonneg hc (le_of_lt hr')) (div_nonneg hc (le_of_lt hr))
    (div_le_div_of_nonneg_left hc hr hrr')

private lemma intervalIntegrable_comp_div {F : ℝ → ℝ} (hF : MonotoneOn F (Set.Ici 0))
    {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => F (c / r)) volume a b :=
  ((antitoneOn_comp_div hF hc).mono fun x (hx : x ∈ Set.uIcc a b) =>
    lt_of_lt_of_le (lt_min ha hb) hx.1).intervalIntegrable

private lemma integral_comp_div_eq_zero {F : ℝ → ℝ} (hF0 : ∀ x, 0 ≤ x → x < 1 → F x = 0)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ r in (1 : ℝ)..min ρ n, F (ρ / r) = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [min_eq_left (by linarith), intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  refine Filter.Eventually.of_forall fun r hr => ?_
  rw [Set.uIoc_of_ge hρ1.le] at hr
  have hr0 : 0 < r := lt_of_le_of_lt hρ0 hr.1
  exact hF0 _ (div_nonneg hρ0 hr0.le) ((div_lt_one hr0).2 hr.1)

-- One step `G ρ = F (b ρ) + ∫ r in 1..min ρ n, F (ρ / r)` of an integral recursion keeps the three
-- properties the bounds use: `0` on `[0, 1)`, nonnegative and monotone on `[0, ∞)`.
private lemma step {F G b : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hG : ∀ ρ, G ρ = F (b ρ) + ∫ r in (1 : ℝ)..min ρ n, F (ρ / r))
    (hF0 : ∀ x, 0 ≤ x → x < 1 → F x = 0) (hFnn : ∀ x, 0 ≤ x → 0 ≤ F x)
    (hFm : MonotoneOn F (Set.Ici 0))
    (hb0 : ∀ x, 0 ≤ x → 0 ≤ b x) (hb1 : ∀ x, 0 ≤ x → x < 1 → b x < 1)
    (hbm : MonotoneOn b (Set.Ici 0)) :
    (∀ x, 0 ≤ x → x < 1 → G x = 0) ∧ (∀ x, 0 ≤ x → 0 ≤ G x) ∧ MonotoneOn G (Set.Ici 0) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : ∀ x, 0 ≤ x → x < 1 → G x = 0 := fun x hx0 hx1 => by
    rw [hG, hF0 _ (hb0 x hx0) (hb1 x hx0 hx1), integral_comp_div_eq_zero hF0 hn hx0 hx1,
      add_zero]
  have hnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx0 => by
    rcases lt_or_ge x 1 with hx1 | hx1
    · rw [h0 x hx0 hx1]
    rw [hG]
    refine add_nonneg (hFnn _ (hb0 x hx0)) (intervalIntegral.integral_nonneg (le_min hx1 hn')
      fun r hr => hFnn _ (div_nonneg hx0 (by linarith [hr.1])))
  refine ⟨h0, hnn, fun x hx y hy hxy => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  rcases lt_or_ge x 1 with hx1 | hx1
  · rw [h0 x hx0 hx1]
    exact hnn y hy0
  have hy1 : 1 ≤ y := hx1.trans hxy
  have hm1 : (1 : ℝ) ≤ min x n := le_min hx1 hn'
  have hmm : min x (n : ℝ) ≤ min y n := min_le_min_right _ hxy
  rw [hG, hG]
  refine add_le_add (hFm (hb0 x hx0) (hb0 y hy0) (hbm hx hy hxy)) ?_
  calc ∫ r in (1 : ℝ)..min x n, F (x / r)
      ≤ ∫ r in (1 : ℝ)..min x n, F (y / r) := by
        refine intervalIntegral.integral_mono_on hm1
          (intervalIntegrable_comp_div hFm hx0 one_pos (by linarith))
          (intervalIntegrable_comp_div hFm hy0 one_pos (by linarith)) fun r hr => ?_
        have hr0 : 0 < r := by linarith [hr.1]
        exact hFm (div_nonneg hx0 hr0.le) (div_nonneg hy0 hr0.le)
          (div_le_div_of_nonneg_right hxy hr0.le)
    _ ≤ ∫ r in (1 : ℝ)..min y n, F (y / r) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := 1) (b := min x n)
          (c := min y n)
          (intervalIntegrable_comp_div hFm hy0 one_pos (by linarith))
          (intervalIntegrable_comp_div hFm hy0 (by linarith) (by linarith))]
        have := intervalIntegral.integral_nonneg (μ := volume) hmm fun r hr =>
          hFnn (y / r) (div_nonneg hy0 (by linarith [hr.1]))
        linarith

private lemma base :
    (∀ x : ℝ, 0 ≤ x → x < 1 → (if 1 ≤ x then (1 : ℝ) else 0) = 0) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ if 1 ≤ x then (1 : ℝ) else 0) ∧
      MonotoneOn (fun x : ℝ => if 1 ≤ x then (1 : ℝ) else 0) (Set.Ici 0) := by
  refine ⟨fun x _ hx => by simp [not_le.2 hx], fun x _ => by split_ifs <;> norm_num,
    fun x _ y _ hxy => ?_⟩
  dsimp only
  split_ifs with h1 h2 h2 <;> first | exact absurd (h1.trans hxy) h2 | norm_num

private lemma upperBound_aux (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (∀ x, 0 ≤ x → x < 1 → upperBound n k x = 0) ∧ (∀ x, 0 ≤ x → 0 ≤ upperBound n k x) ∧
      MonotoneOn (upperBound n k) (Set.Ici 0) := by
  induction k with
  | zero => exact base
  | succ k ih =>
    exact step (b := id) hn (upperBound_succ n k) ih.1 ih.2.1 ih.2.2 (fun x hx => hx)
      (fun x _ hx => hx) monotoneOn_id

private lemma lowerBound_aux (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (∀ x, 0 ≤ x → x < 1 → lowerBound n k x = 0) ∧ (∀ x, 0 ≤ x → 0 ≤ lowerBound n k x) ∧
      MonotoneOn (lowerBound n k) (Set.Ici 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => exact base
  | succ k ih =>
    refine step (b := fun x => x / n) hn (lowerBound_succ n k) ih.1 ih.2.1 ih.2.2
      (fun x hx => div_nonneg hx hn'.le) (fun x hx0 hx => ?_)
      (fun x _ y _ hxy => div_le_div_of_nonneg_right hxy hn'.le)
    rw [div_lt_one hn']
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem upperBound_eq_zero_of_lt_one (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : upperBound n k ρ = 0 :=
  (upperBound_aux n hn k).1 ρ hρ0 hρ1

theorem upperBound_nonneg (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ upperBound n k ρ :=
  (upperBound_aux n hn k).2.1 ρ hρ

theorem upperBound_monotoneOn (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    MonotoneOn (upperBound n k) (Set.Ici 0) :=
  (upperBound_aux n hn k).2.2

theorem lowerBound_eq_zero_of_lt_one (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : lowerBound n k ρ = 0 :=
  (lowerBound_aux n hn k).1 ρ hρ0 hρ1

theorem lowerBound_nonneg (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ lowerBound n k ρ :=
  (lowerBound_aux n hn k).2.1 ρ hρ

theorem lowerBound_monotoneOn (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    MonotoneOn (lowerBound n k) (Set.Ici 0) :=
  (lowerBound_aux n hn k).2.2

-- For one experiment, `upperBound n 1 ρ = min ρ n` for `ρ ≥ 1`.
theorem upperBound_one (n : ℕ) (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    upperBound n 1 ρ = min ρ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [upperBound_succ, upperBound_zero, ite_eq_left hρ,
    intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun r hr => ?_]
  · simp
  rw [Set.uIcc_of_le (le_min hρ hn')] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  simp only [upperBound_zero]
  rw [ite_eq_left ((one_le_div hr0).2 (hr.2.trans (min_le_left _ _)))]

-- For one experiment, `lowerBound n 1 ρ = min ρ n - 1`, plus `1` once `ρ ≥ n`, for `ρ ≥ 1`.
theorem lowerBound_one (n : ℕ) (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    lowerBound n 1 ρ = (if (n : ℝ) ≤ ρ then 1 else 0) + (min ρ n - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [lowerBound_succ, lowerBound_zero,
    intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun r hr => ?_]
  · simp [one_le_div hn0]
  rw [Set.uIcc_of_le (le_min hρ hn')] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  simp only [lowerBound_zero]
  rw [ite_eq_left ((one_le_div hr0).2 (hr.2.trans (min_le_left _ _)))]

/-! ### The bounds -/

private lemma integral_count_eq (n k : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ r in (1 : ℝ)..n, (count n k (ρ / r) : ℝ) =
      ∫ r in (1 : ℝ)..min ρ n, (count n k (ρ / r) : ℝ) := by
  have hF : MonotoneOn (fun x => (count n k x : ℝ)) (Set.Ici 0) :=
    (count_cast_mono n k).monotoneOn _
  rcases le_or_gt (n : ℝ) ρ with hnρ | hρn
  · rw [min_eq_right hnρ]
  rw [min_eq_left hρn.le, ← intervalIntegral.integral_add_adjacent_intervals (b := ρ)
    (intervalIntegrable_comp_div hF (by linarith) one_pos (by linarith))
    (intervalIntegrable_comp_div hF (by linarith) (by linarith) (by linarith))]
  rw [intervalIntegral.integral_congr_ae (a := ρ) (b := n) (g := fun _ => (0 : ℝ))]
  · simp
  refine Filter.Eventually.of_forall fun r hr => ?_
  rw [Set.uIoc_of_le hρn.le] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  simp [count_eq_zero_of_lt_one n k ((div_lt_one hr0).2 hr.1)]

theorem count_le_upperBound (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (count n k ρ : ℝ) ≤ upperBound n k ρ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction k generalizing ρ with
  | zero => rw [count_zero, upperBound_zero]
  | succ k ih =>
    rcases lt_or_ge ρ 1 with h1 | h1
    · rw [count_eq_zero_of_lt_one _ _ h1, upperBound_eq_zero_of_lt_one n hn (k + 1) hρ h1]
      simp
    have hF : MonotoneOn (fun x => (count n k x : ℝ)) (Set.Ici 0) :=
      (count_cast_mono n k).monotoneOn _
    have hm1 : (1 : ℝ) ≤ min ρ n := le_min h1 hn'
    have hfa : AntitoneOn (fun r : ℝ => (count n k (ρ / r) : ℝ)) (Set.Icc ((1 : ℕ) : ℝ) n) :=
      (antitoneOn_comp_div hF hρ).mono fun r hr =>
        lt_of_lt_of_le one_pos (by simpa using hr.1)
    have hcmp := hfa.sum_le_integral_Ico hn
    rw [Nat.cast_one, integral_count_eq n k h1] at hcmp
    calc (count n (k + 1) ρ : ℝ)
        = (count n k ρ : ℝ) + ∑ i ∈ Ico 1 n, (count n k (ρ / ((i + 1 : ℕ) : ℝ)) : ℝ) := by
          rw [count_succ, Nat.cast_sum, ← insert_Icc_add_one_left_eq_Icc hn,
            sum_insert (by simp), ← Ico_add_one_right_eq_Icc,
            sum_Ico_add' (fun i : ℕ => (count n k (ρ / (i : ℝ)) : ℝ))]
          simp
      _ ≤ (count n k ρ : ℝ) + ∫ r in (1 : ℝ)..min ρ n, (count n k (ρ / r) : ℝ) :=
          add_le_add le_rfl hcmp
      _ ≤ upperBound n k ρ + ∫ r in (1 : ℝ)..min ρ n, upperBound n k (ρ / r) :=
          add_le_add (ih hρ) (intervalIntegral.integral_mono_on hm1
            (intervalIntegrable_comp_div hF hρ one_pos (by linarith))
            (intervalIntegrable_comp_div (upperBound_monotoneOn n hn k) hρ one_pos
              (by linarith))
            fun r hr => ih (div_nonneg hρ (by linarith [hr.1])))
      _ = upperBound n (k + 1) ρ := (upperBound_succ n k ρ).symm

theorem lowerBound_le_count (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    lowerBound n k ρ ≤ count n k ρ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction k generalizing ρ with
  | zero => rw [count_zero, lowerBound_zero]
  | succ k ih =>
    rcases lt_or_ge ρ 1 with h1 | h1
    · rw [count_eq_zero_of_lt_one _ _ h1, lowerBound_eq_zero_of_lt_one n hn (k + 1) hρ h1]
      simp
    have hF : MonotoneOn (fun x => (count n k x : ℝ)) (Set.Ici 0) :=
      (count_cast_mono n k).monotoneOn _
    have hm1 : (1 : ℝ) ≤ min ρ n := le_min h1 hn'
    have hfa : AntitoneOn (fun r : ℝ => (count n k (ρ / r) : ℝ)) (Set.Icc ((1 : ℕ) : ℝ) n) :=
      (antitoneOn_comp_div hF hρ).mono fun r hr =>
        lt_of_lt_of_le one_pos (by simpa using hr.1)
    have hcmp := hfa.integral_le_sum_Ico hn
    rw [Nat.cast_one, integral_count_eq n k h1] at hcmp
    calc lowerBound n (k + 1) ρ
        = lowerBound n k (ρ / n) + ∫ r in (1 : ℝ)..min ρ n, lowerBound n k (ρ / r) :=
          lowerBound_succ n k ρ
      _ ≤ (count n k (ρ / n) : ℝ) + ∫ r in (1 : ℝ)..min ρ n, (count n k (ρ / r) : ℝ) :=
          add_le_add (ih (div_nonneg hρ (by linarith))) (intervalIntegral.integral_mono_on hm1
            (intervalIntegrable_comp_div (lowerBound_monotoneOn n hn k) hρ one_pos
              (by linarith))
            (intervalIntegrable_comp_div hF hρ one_pos (by linarith))
            fun r hr => ih (div_nonneg hρ (by linarith [hr.1])))
      _ ≤ (count n k (ρ / n) : ℝ) + ∑ i ∈ Ico 1 n, (count n k (ρ / (i : ℝ)) : ℝ) :=
          add_le_add le_rfl hcmp
      _ = count n (k + 1) ρ := by
          rw [count_succ, Nat.cast_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hn,
            add_comm]

/-! ### The null probability -/

theorem measure_pi_uniformOn_prod_le (n k : ℕ) (hn : 1 ≤ n) (ρ : ℝ) :
    Measure.pi (fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ))
        {r | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} = count n k ρ / (n : ℝ≥0∞) ^ k := by
  classical
  set U : Measure ℕ := uniformOn (Set.Icc 1 n : Set ℕ) with hU
  have hne : (Set.Icc 1 n : Set ℕ).Nonempty := ⟨1, Set.left_mem_Icc.2 hn⟩
  have : IsProbabilityMeasure U := isProbabilityMeasure_uniformOn (Set.finite_Icc 1 n) hne
  set B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Icc 1 n with hB
  have hUsing : ∀ j ∈ Icc 1 n, U {j} = (n : ℝ≥0∞)⁻¹ := by
    intro j hj
    have h := uniformOn_apply_finset (Ω := ℕ) (s := Icc 1 n) (t := {j})
    rw [coe_Icc, coe_singleton] at h
    rw [hU, h, inter_singleton_of_mem hj, card_singleton, Nat.card_Icc, Nat.add_sub_cancel]
    simp
  have hsing : ∀ x ∈ B, Measure.pi (fun _ => U) {x} = ((n : ℝ≥0∞) ^ k)⁻¹ := by
    intro x hx
    rw [← Set.univ_pi_singleton, Measure.pi_pi,
      Finset.prod_congr rfl fun i _ => hUsing (x i) (Fintype.mem_piFinset.1 hx i)]
    simp [ENNReal.inv_pow]
  have hBc : Measure.pi (fun _ => U) (↑B : Set (Fin k → ℕ))ᶜ = 0 := by
    have hBeq : (↑B : Set (Fin k → ℕ)) = Set.univ.pi fun _ => Set.Icc 1 n := by
      ext x
      simp [hB]
    rw [hBeq, prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
      Measure.pi_pi]
    simp [hU, uniformOn_self (Set.finite_Icc 1 n) hne]
  rw [← measure_inter_conull hBc]
  have hTB : {r : Fin k → ℕ | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} ∩ ↑B =
      ↑({x ∈ B | ((∏ i, x i : ℕ) : ℝ) ≤ ρ}) := by
    ext x
    simp [and_comm]
  rw [hTB, ← sum_measure_singleton, sum_congr rfl fun x hx => hsing x (mem_filter.1 hx).1,
    sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rfl

theorem measure_prod_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n k : ℕ} (hn : 1 ≤ n) (R : Fin k → Ω → ℕ)
    (hind : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (uniformOn (Set.Icc 1 n : Set ℕ)) P)
    (ρ : ℝ) :
    P {ω | ((∏ i, R i ω : ℕ) : ℝ) ≤ ρ} = count n k ρ / (n : ℝ≥0∞) ^ k := by
  have hR : ∀ i, AEMeasurable (R i) P := fun i => (hlaw i).aemeasurable
  have hT : MeasurableSet {r : Fin k → ℕ | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} :=
    (Set.to_countable _).measurableSet
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map hR).1 hind
  have hlaws : (fun i => P.map (R i)) = fun _ => uniformOn (Set.Icc 1 n : Set ℕ) :=
    funext fun i => (hlaw i).map_eq
  rw [← measure_pi_uniformOn_prod_le n k hn ρ, ← hlaws, ← hmap,
    Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hR) hT]
  rfl

/-! ### The page -/

/-- **Null distribution recursion and integral bounds for the rank product.** Let $n \ge 1$.
For natural $k$ and real $\rho$ let $G_k(\rho)$ be the rank product count
$$G_k(\rho) = \sum_{r_1=1}^{n} \cdots \sum_{r_k=1}^{n} \Theta(\rho - r_1 r_2 \cdots r_k),
\qquad \Theta(x) = \mathbf 1[x \ge 0],$$
the number of rank vectors $(r_1, \dots, r_k) \in \{1, \dots, n\}^k$ with
$r_1 r_2 \cdots r_k \le \rho$, and let $\overline G_k$ and $\underline G_k$ be given by
$\overline G_0(\rho) = \underline G_0(\rho) = \Theta(\rho - 1)$ and the oriented integrals
$$\overline G_{k+1}(\rho) = \overline G_k(\rho) + \int_1^{\min(\rho, n)} \overline G_k(\rho/r)\,dr,
\qquad \underline G_{k+1}(\rho) = \underline G_k(\rho/n) +
\int_1^{\min(\rho, n)} \underline G_k(\rho/r)\,dr.$$
Then:

1. For every $k$ and every real $\rho$, under the product of $k$ uniform laws on
   $\{1, \dots, n\}$, the joint law of $k$ independent ranks each uniform on $\{1, \dots, n\}$,
   the rank product $r_1 r_2 \cdots r_k$ is at most $\rho$ with probability $G_k(\rho)/n^k$.
2. $G_0(\rho) = \Theta(\rho - 1)$, and for every $k$, $G_k(\rho) = 0$ for $\rho < 1$ and
   $G_k(\rho) = n^k$ for $\rho \ge n^k$.
3. For every $k$ and every real $\rho$,
   $$G_{k+1}(\rho) = \sum_{r=1}^{n} G_k(\rho/r) = G_k(\rho) + \sum_{2 \le r \le \min(\rho, n)}
   G_k(\rho/r),$$
   the last sum running over the integers $r$ with $2 \le r \le \min(\rho, n)$, none when
   $\rho < 2$.
4. For every $k$ and every $\rho \ge 0$, $\underline G_k(\rho) \le G_k(\rho) \le
   \overline G_k(\rho)$.

T. Heskes, R. Eisinga and R. Breitling, BMC Bioinformatics 15 (2014) 367, Methods, define
$G_k(\rho)$ by the sum above and $G_k(\rho)/n^k$ as the null probability in 1, state the
boundary values in 2 and the recursion 3 as Eq (1), and state the upper bound in 4 for
$\rho \le n^k$ in Theorem 1 (proof in Additional file 1). Their Theorem 1 also states a lower
bound for the recursion with $\underline G_k(\max(1, \rho/n))$ in place of
$\underline G_k(\rho/n)$, which fails: for $n = 2$, $k = 2$ and $\rho = 3$ that recursion gives
$5/2 + 3 \log(4/3) > 3 = G_2(3)$, with $\log$ the natural logarithm. -/
theorem count_null_recursion_integral_bounds (n : ℕ) (hn : 1 ≤ n) :
    (∀ (k : ℕ) (ρ : ℝ), Measure.pi (fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ))
        {r | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} = count n k ρ / (n : ℝ≥0∞) ^ k) ∧
    (∀ ρ : ℝ, (count n 0 ρ : ℝ) = if 1 ≤ ρ then 1 else 0) ∧
    (∀ (k : ℕ) (ρ : ℝ), ρ < 1 → count n k ρ = 0) ∧
    (∀ (k : ℕ) (ρ : ℝ), (n : ℝ) ^ k ≤ ρ → count n k ρ = n ^ k) ∧
    (∀ (k : ℕ) (ρ : ℝ), count n (k + 1) ρ = ∑ r ∈ Icc 1 n, count n k (ρ / r)) ∧
    (∀ (k : ℕ) (ρ : ℝ), count n (k + 1) ρ =
        count n k ρ + ∑ r ∈ Icc 2 n with ((r : ℕ) : ℝ) ≤ ρ, count n k (ρ / r)) ∧
    (∀ (k : ℕ) (ρ : ℝ), 0 ≤ ρ →
        lowerBound n k ρ ≤ count n k ρ ∧ (count n k ρ : ℝ) ≤ upperBound n k ρ) :=
  ⟨fun k ρ => measure_pi_uniformOn_prod_le n k hn ρ,
    count_zero n, fun k _ h => count_eq_zero_of_lt_one n k h,
    fun k _ h => count_eq_pow_of_le n k h, count_succ n, fun k ρ => count_succ_eq_add n k hn ρ,
    fun k _ hρ => ⟨lowerBound_le_count n hn k hρ, count_le_upperBound n hn k hρ⟩⟩

/-! ### Power bands of the upper bound -/

/-- Fix a positive integer `n` and a natural number `k`. Write $U_{n,k}(\rho)$ for the
upper integral recursion (2). For every real $\rho\ge n^k$, including $\rho=n^k$,
$$U_{n,k}(\rho)=n^k.$$

Source: Heskes, Eisinga and Breitling (2014), Eq. (5), with $\Delta=1$. -/
theorem upperBound_eq_pow_of_pow_le (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ}
    (hρ : (n : ℝ) ^ k ≤ ρ) : upperBound n k ρ = (n : ℝ) ^ k := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction k generalizing ρ with
  | zero =>
    have hρ' : 1 ≤ ρ := by simpa using hρ
    simp [upperBound_zero, hρ']
  | succ k ih =>
    have hp : 1 ≤ (n : ℝ) ^ k := one_le_pow₀ hn'
    have hρ' : (n : ℝ) ^ k * n ≤ ρ := by simpa only [pow_succ] using hρ
    have hkρ : (n : ℝ) ^ k ≤ ρ :=
      (le_mul_of_one_le_right (by positivity) hn').trans hρ'
    have hnρ : (n : ℝ) ≤ ρ :=
      (le_mul_of_one_le_left (by positivity) hp).trans hρ'
    have hconst : (∫ r in (1 : ℝ)..(n : ℝ), upperBound n k (ρ / r)) =
        ∫ _ in (1 : ℝ)..(n : ℝ), (n : ℝ) ^ k := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hn'] at hr
      apply ih
      exact (le_div_iff₀ (zero_lt_one.trans_le hr.1)).2
        ((mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans hρ')
    rw [upperBound_succ, min_eq_right hnρ, ih hkρ, hconst, intervalIntegral.integral_const,
      smul_eq_mul, pow_succ]
    ring

/-- For natural numbers `n`, `k` and `p` and a real threshold $\rho$, write $U_{n,k}$ for
the upper integral recursion (2). The band function is
$$U_{n,k,p}(\rho)=U_{n,k}(\max\{n^p,\min\{\rho,n^{p+1}\}\}).$$
The max–min expression, defined here, gives a total function on real thresholds for use
in integrals.

Source: Heskes, Eisinga and Breitling (2014), Eq. (5), with $\Delta=1$. -/
noncomputable def upperBoundOnBand (n k p : ℕ) (ρ : ℝ) : ℝ :=
  upperBound n k (max ((n : ℝ) ^ p) (min ρ ((n : ℝ) ^ (p + 1))))

/-- Fix natural numbers `n`, `k` and `p`. For every real $\rho$ in the closed band
$[n^p,n^{p+1}]$, the clamped upper recursion
$U_{n,k,p}(\rho)=U_{n,k}(\max\{n^p,\min\{\rho,n^{p+1}\}\})$ has value $U_{n,k}(\rho)$.

Source: derived here. -/
theorem upperBoundOnBand_eq {n k p : ℕ} {ρ : ℝ} (hlo : (n : ℝ) ^ p ≤ ρ)
    (hhi : ρ ≤ (n : ℝ) ^ (p + 1)) : upperBoundOnBand n k p ρ = upperBound n k ρ := by
  rw [upperBoundOnBand, min_eq_left hhi, max_eq_right hlo]

/-- Fix natural numbers `n`, `k` and `p` with $n\ge1$, and a real threshold
$n^{p+1}\le\rho\le n^{p+2}$. Write $U_{n,k}$ for the upper integral recursion (2),
$U_{n,k,q}(x)=U_{n,k}(\max\{n^q,\min\{x,n^{q+1}\}\})$ for natural $q$, and $s=\rho/n^{p+1}$.
Then
$$U_{n,k+1}(\rho)=U_{n,k,p+1}(\rho)
  +\int_1^s U_{n,k,p+1}(\rho/r)\,dr+\int_s^n U_{n,k,p}(\rho/r)\,dr.$$

Source: Heskes, Eisinga and Breitling (2014), Eq. (6), with $\Delta=1$: for $p<k$ the identity is
their recursion for the piece $\tilde G_{k+1,k-p}$ on the half-open band $[n^{p+1},n^{p+2})$; the
closed band and the bands with $p\ge k$ are derived here. -/
theorem upperBound_succ_eq_add_band_integrals (n k p : ℕ) (hn : 1 ≤ n) {ρ : ℝ}
    (hlo : (n : ℝ) ^ (p + 1) ≤ ρ) (hhi : ρ ≤ (n : ℝ) ^ (p + 2)) :
    upperBound n (k + 1) ρ = upperBoundOnBand n k (p + 1) ρ +
      ((∫ r in (1 : ℝ)..ρ / (n : ℝ) ^ (p + 1), upperBoundOnBand n k (p + 1) (ρ / r)) +
        ∫ r in ρ / (n : ℝ) ^ (p + 1)..(n : ℝ), upperBoundOnBand n k p (ρ / r)) := by
  let a : ℝ := (n : ℝ) ^ (p + 1)
  let s : ℝ := ρ / a
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have ha : 0 < a := pow_pos hnpos _
  have han : (n : ℝ) ≤ a := by
    rw [show a = (n : ℝ) ^ p * n from pow_succ _ _]
    exact le_mul_of_one_le_left hnpos.le (one_le_pow₀ hn')
  have hρn : (n : ℝ) ≤ ρ := han.trans hlo
  have hρ0 : 0 ≤ ρ := hnpos.le.trans hρn
  have hρa : ρ ≤ a * n := hhi.trans_eq (pow_succ (n : ℝ) (p + 1))
  have hs1 : 1 ≤ s := (one_le_div ha).2 hlo
  have hsn : s ≤ n := (div_le_iff₀ ha).2 (by simpa only [mul_comm] using hρa)
  have hs_mul : a * s = ρ := by rw [mul_comm, show s = ρ / a from rfl, div_mul_cancel₀ _ ha.ne']
  have h1 : (∫ r in (1 : ℝ)..s, upperBound n k (ρ / r)) =
      ∫ r in (1 : ℝ)..s, upperBoundOnBand n k (p + 1) (ρ / r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hs1] at hr
    refine (upperBoundOnBand_eq ?_ ((div_le_self hρ0 hr.1).trans hhi)).symm
    exact (le_div_iff₀ (zero_lt_one.trans_le hr.1)).2
      ((mul_le_mul_of_nonneg_left hr.2 ha.le).trans_eq hs_mul)
  have h2 : (∫ r in s..(n : ℝ), upperBound n k (ρ / r)) =
      ∫ r in s..(n : ℝ), upperBoundOnBand n k p (ρ / r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hsn] at hr
    have hr0 : 0 < r := zero_lt_one.trans_le (hs1.trans hr.1)
    symm
    apply upperBoundOnBand_eq
    · exact (le_div_iff₀ hr0).2
        (((mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans_eq (pow_succ _ _).symm).trans
          hlo)
    · apply (div_le_iff₀ hr0).2
      change ρ ≤ a * r
      calc
        ρ = a * s := hs_mul.symm
        _ ≤ a * r := mul_le_mul_of_nonneg_left hr.1 ha.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_div (upperBound_monotoneOn n hn k) hρ0 zero_lt_one
      (zero_lt_one.trans_le hs1))
    (intervalIntegrable_comp_div (upperBound_monotoneOn n hn k) hρ0
      (zero_lt_one.trans_le hs1) hnpos)
  change _ = _ + ((∫ r in (1 : ℝ)..s, _) + ∫ r in s..(n : ℝ), _)
  rw [upperBound_succ, min_eq_right hρn, ← hsplit, h1, h2,
    upperBoundOnBand_eq hlo hhi]

/-- Fix natural numbers `n` and `k`. Write $U_{n,k}$ for the upper integral recursion (2)
and $U_{n,k,0}(x)=U_{n,k}(\max\{1,\min\{x,n\}\})$ for its clamped bottom band.
For every real $1\le\rho\le n$,
$$U_{n,k+1}(\rho)=U_{n,k,0}(\rho)+\int_1^\rho U_{n,k,0}(\rho/r)\,dr.$$

Source: Heskes, Eisinga and Breitling (2014), Eq. (7), with $\Delta=1$: their recursion for the
piece $\tilde G_{k+1,k+1}$ on $[1,n)$; the endpoint $\rho=n$ is derived here. -/
theorem upperBound_succ_eq_add_bottom_band (n k : ℕ) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hρn : ρ ≤ n) :
    upperBound n (k + 1) ρ = upperBoundOnBand n k 0 ρ +
      ∫ r in (1 : ℝ)..ρ, upperBoundOnBand n k 0 (ρ / r) := by
  have h : (∫ r in (1 : ℝ)..ρ, upperBound n k (ρ / r)) =
      ∫ r in (1 : ℝ)..ρ, upperBoundOnBand n k 0 (ρ / r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hρ] at hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr.1
    symm
    apply upperBoundOnBand_eq
    · simpa using (one_le_div hr0).2 hr.2
    · simpa using (div_le_self (zero_le_one.trans hρ) hr.1).trans hρn
  rw [upperBound_succ, min_eq_left hρn, h,
    upperBoundOnBand_eq (n := n) (k := k) (p := 0) (by simpa using hρ) (by simpa using hρn)]

end MathlibExt.Probability.Statistics.RankProduct
