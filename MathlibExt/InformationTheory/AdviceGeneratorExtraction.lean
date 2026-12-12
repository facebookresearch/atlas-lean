/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weighted advice packing for generator-based extraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7, Proposition 7.72 and proof of Theorem 7.73, pp. 266–268.
Vadhan obtains an explicit extractor from a particular black-box generator construction. This is a
finite implication for supplied components, with a nonuniform source bound and no construction or
runtime claim. -/

public section

namespace InformationTheory.AdviceExtraction

open Finset

private abbrev Table (n : ℕ) := Fin n → Bool
private abbrev Gen (n d m : ℕ) := Table n → Fin d → Fin m

/-- **Source mass of the heaviest tables.**
For a finite source with nonnegative weights, take the greatest sum on a set of at most $K$
points. Ties need no ordering; for $K$ exceeding the support this is the total source mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, discussion on p. 268; the source bounds the mass of describable functions by count times atom cap. The attained source-specific maximum is defined here. -/
noncomputable def heavy {X : Type*} [Fintype X] (p : X → ℝ) (K : ℕ) : ℝ :=
  (univ.filter fun S : Finset X ↦ S.card ≤ K).sup' ⟨∅, by simp⟩ (fun S ↦ ∑ x ∈ S, p x)

private lemma heaviest {X : Type*} [Fintype X] (p : X → ℝ) (K : ℕ) :
    ∃ S : Finset X, S.card ≤ K ∧ heavy p K = ∑ x ∈ S, p x := by
  unfold heavy; obtain ⟨S, hs, h⟩ := exists_mem_eq_sup' _ (fun S : Finset X ↦ ∑ x ∈ S, p x)
  exact ⟨S, (mem_filter.mp hs).2, h⟩

private lemma le_heavy {X : Type*} [Fintype X] (p : X → ℝ) {S : Finset X} {K : ℕ}
    (h : S.card ≤ K) : ∑ x ∈ S, p x ≤ heavy p K :=
  le_sup' (s := univ.filter fun T : Finset X ↦ T.card ≤ K) (fun T ↦ ∑ x ∈ T, p x)
    (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- **Attained packing mass.**
For a finite table space, a set of at most $K$ tables attains the packing mass, and every other
such set has at most
that mass. This characterization does not depend on a tie-breaking order among tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, p. 268; the source bounds the mass covered by advice. This extremal characterization of the refined bound is proved here. -/
theorem heavy_spec {X : Type*} [Fintype X] (p : X → ℝ) (K : ℕ) :
    (∀ S : Finset X, S.card ≤ K → ∑ x ∈ S, p x ≤ heavy p K) ∧
    ∃ S : Finset X, S.card ≤ K ∧ heavy p K = ∑ x ∈ S, p x :=
  ⟨fun _ h ↦ le_heavy p h, heaviest p K⟩

private lemma heavy_nn {X : Type*} [Fintype X] (p : X → ℝ) (K : ℕ) :
    0 ≤ heavy p K := by simpa using le_heavy p (S := ∅) (K := K) (by simp)

/-- **Atom-cap estimate for advice mass.**
If a source on a finite set has no atom heavier than $b\ge0$, its heaviest $K$ atoms together
weigh at
most $Kb$. The cap may be loose; the maximum also accounts for the smaller atoms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, p. 268; here the source's description-count estimate is stated for the maximum over subsets under a real atom cap. -/
theorem heavy_cap {X : Type*} [Fintype X] (p : X → ℝ) (K : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hp : ∀ x, p x ≤ b) : heavy p K ≤ K * b := by
  obtain ⟨S, hS, he⟩ := heaviest p K; rw [he]
  calc ∑ x ∈ S, p x ≤ ∑ _ ∈ S, b := sum_le_sum fun x _ ↦ hp x
    _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hb

/-- **Uniform seed acceptance.**
For a fixed truth table and a set of output symbols, count the fraction of seed labels whose
generator value lies in the set. The seed alphabet is nonempty in probability statements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Construction 7.71, p. 266; its oracle generator is represented here by one row of a finite table. -/
@[expose] noncomputable def rate {d m : ℕ} (g : Fin d → Fin m) (T : Finset (Fin m)) : ℝ :=
  ((univ.filter fun j ↦ g j ∈ T).card : ℝ) / d

private noncomputable abbrev density {m : ℕ} (T : Finset (Fin m)) := (T.card : ℝ) / m
private lemma rate_le_one {d m : ℕ} [NeZero d] (g : Fin d → Fin m) (T : Finset (Fin m)) :
    rate g T ≤ 1 := by
  rw [rate, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos d)), one_mul]
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin d)

/-- **Seeded output mass.**
With truth-table weights $p(f)$ and a fresh uniform seed, the probability of $y$ is the
weighted sum of its row frequencies. The seed is not retained with the output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, proof sketch of Theorem 7.73, p. 267; the extractor samples the generator row of a random truth table. This is its finite output law. -/
@[expose] noncomputable def output {n d m : ℕ} (G : (Fin n → Bool) → Fin d → Fin m)
    (p : (Fin n → Bool) → ℝ) (y : Fin m) := ∑ f, p f * rate (G f) {y}

private lemma sum_rate {d m : ℕ} (g : Fin d → Fin m) (T : Finset (Fin m)) :
    ∑ y ∈ T, rate g {y} = rate g T := by
  simp only [rate, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← sum_div, mem_singleton]; congr 1; rw [sum_comm]; simp

private lemma output_event {n d m : ℕ} (G : Gen n d m) (p : Table n → ℝ) (T : Finset (Fin m)) :
    ∑ y ∈ T, output G p y = ∑ f, p f * rate (G f) T := by
  unfold output; rw [sum_comm]; simp only [← mul_sum, sum_rate]

/-- **Packed reconstruction for one-sided distinguishers.**
For each test $T$ there is a finite pool of permitted advice. If a row exceeds uniform
acceptance by strictly more than $e$, one advice in that pool predicts every queried bit
with success strictly above one half. The response gives the probability of answering true;
choice of advice may depend on the table and test but not on the queried bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.1, Definition 7.65, pp. 261–262;
the book requires success at least two thirds and a time bound. Here only bit marginals, strict
majority and individually specified advice pools are required. -/
abbrev Reconstructs {n d m : ℕ} {Z : Type*} (G : (Fin n → Bool) → Fin d → Fin m) (e : ℝ)
    (A : Finset (Fin m) → Finset Z) (R : Finset (Fin m) → Z → Fin n → ℝ) :=
  ∀ T f, (T.card : ℝ) / m + e < rate (G f) T → ∃ z ∈ A T, ∀ i,
    R T z i ∈ Set.Icc 0 1 ∧ 1 / 2 < (if f i then R T z i else 1 - R T z i)

private noncomputable def named {n m : ℕ} {Z : Type*} (T : Finset (Fin m)) (A : Finset Z)
    (R : Finset (Fin m) → Z → Fin n → ℝ) : Finset (Table n) :=
  A.image fun z i ↦ decide (1 / 2 < R T z i)

private lemma identified {n d m : ℕ} {Z : Type*} {G : Gen n d m} {e : ℝ}
    {A : Finset (Fin m) → Finset Z} {R : Finset (Fin m) → Z → Fin n → ℝ}
    (hr : Reconstructs G e A R) (T : Finset (Fin m)) (f : Table n)
    (h : density T + e < rate (G f) T) : f ∈ named T (A T) R := by
  obtain ⟨z, hz, hi⟩ := hr T f h; apply mem_image.mpr; refine ⟨z, hz, funext fun i ↦ ?_⟩
  have H := (hi i).2; cases hb : f i <;> simp [hb] at H ⊢ <;> linarith

/-- **Event excess controlled by the heaviest truth tables.**
If a test of uniform density $u$ can use at most $K$ advice values, its output excess is
at most $e+(1-u-e)_+H_K$, where $H_K$ is the source mass of its $K$ heaviest tables. Thus
the good rows are not charged twice and the test's own density limits the worst bad row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Proposition 7.72 and proof of Theorem 7.73, pp. 266–268;
the source counts distinguished tables and applies a min-entropy bound. The density-dependent
estimate with the actual source weights is proved here. -/
theorem event_bound {n d m K : ℕ} [NeZero d] {Z : Type*} {G : (Fin n → Bool) → Fin d → Fin m}
    {A : Finset (Fin m) → Finset Z} {R : Finset (Fin m) → Z → Fin n → ℝ} {e : ℝ}
    (hr : Reconstructs G e A R) (p : (Fin n → Bool) → ℝ) (hp : ∀ f, 0 ≤ p f) (ht : ∑ f, p f = 1)
    (T : Finset (Fin m)) (hk : (A T).card ≤ K) :
    (∑ y ∈ T, output G p y) - (T.card : ℝ) / m ≤
      e + max 0 (1 - (T.card : ℝ) / m - e) * heavy p K := by
  let u := density T; let c := max 0 (1 - u - e); let S := named T (A T) R
  have hb : ∑ f ∈ S, p f ≤ heavy p K := le_heavy p (card_image_le.trans hk)
  have he (f : Table n) : rate (G f) T ≤ u + e + if f ∈ S then c else 0 := by
    split_ifs with h
    · have := rate_le_one (G f) T; have H : 1 - u - e ≤ c := le_max_right ..; linarith
    · rw [add_zero]; exact le_of_not_gt fun H ↦ h (identified hr T f H)
  have H := sum_le_sum (s := univ) fun f _ ↦ mul_le_mul_of_nonneg_left (he f) (hp f)
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_mul, ht, one_mul,
    sum_ite_mem, univ_inter] at H
  rw [output_event]; change _ - u ≤ e + c * heavy p K
  nlinarith only [H, mul_le_mul_of_nonneg_right hb (show 0 ≤ c from le_max_left ..)]

/-- **Statistical error against uniform output.**
For a law $q$ on $m>0$ labels, its error is half the sum of the absolute deviations from
$1/m$. This is a property of the entire output law, not the error of a chosen event.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Theorem 7.73, p. 267; the extractor guarantee uses statistical closeness, expressed here by the finite half-sum formula. -/
@[expose] noncomputable def error {m : ℕ} (q : Fin m → ℝ) := (∑ y, |q y - 1 / m|) / 2

private lemma normalized {n d m : ℕ} [NeZero d] (G : Gen n d m) (p : Table n → ℝ)
    (hp : ∑ f, p f = 1) : ∑ y, output G p y = 1 := by
  rw [output_event]; simpa [rate, NeZero.ne d] using hp

/-- **The mixed row frequencies form a probability law.**
If the source weights are nonnegative and sum to one and the seed alphabet is nonempty,
every output mass is nonnegative and their sum is one, even for identical generator rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, proof of Theorem 7.73, p. 267; the proof uses the generator output as a random variable. Its finite-table normalization is verified here. -/
theorem output_law {n d m : ℕ} [NeZero d] (G : (Fin n → Bool) → Fin d → Fin m)
    (p : (Fin n → Bool) → ℝ) (hp : ∀ f, 0 ≤ p f) (ht : ∑ f, p f = 1) :
    (∀ y, 0 ≤ output G p y) ∧ ∑ y, output G p y = 1 := by
  refine ⟨fun y ↦ sum_nonneg fun f _ ↦ mul_nonneg (hp f) ?_, normalized G p ht⟩
  unfold rate; positivity

private lemma submass {m : ℕ} (q : Fin m → ℝ) (T : Finset (Fin m)) :
    (∑ y ∈ T, q y) - T.card / (m : ℝ) = ∑ y ∈ T, (q y - 1 / m) := by
  simp [sum_sub_distrib, nsmul_eq_mul, div_eq_mul_inv]

/-- **The positive-excess event attains the error.**
For a normalized output table, the event of labels with mass strictly above $1/m$ attains
the statistical error as a one-sided excess. No other event has greater excess. Thus a
one-sided row reconstruction hypothesis suffices even though the distance is symmetric.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23(2), pp. 185–186, used in §7.7.2, p. 267; the proof uses one-sided tests. Here an attaining event is exhibited for the finite mass table. -/
theorem positive_event {m : ℕ} [NeZero m] (q : Fin m → ℝ) (hq : ∑ y, q y = 1) :
    let T := univ.filter fun y ↦ 1 / (m : ℝ) < q y
    error q = (∑ y ∈ T, q y) - T.card / (m : ℝ) ∧
      ∀ S : Finset (Fin m), (∑ y ∈ S, q y) - S.card / (m : ℝ) ≤ error q := by
  intro T
  let v y := q y - 1 / (m : ℝ)
  have hv : ∑ y, v y = 0 := by simp [v, sum_sub_distrib, hq, nsmul_eq_mul, NeZero.ne m]
  have eq : error q = ∑ y, max 0 (v y) := by
    rw [error, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), sum_mul]
    calc _ = (∑ y, |v y|) + ∑ y, v y := by rw [hv, add_zero]
      _ = _ := by rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
                  rcases le_total 0 (v y) with h|h <;> simp [*,
                    abs_of_nonneg, abs_of_nonpos]; ring
  rw [eq, submass, sum_filter]; refine ⟨sum_congr rfl fun y _ ↦ ?_, fun S ↦ ?_⟩
  · by_cases h : 1 / (m : ℝ) < q y
    · simp only [v, ite_eq_left h, max_eq_right (sub_nonneg.mpr h.le)]
    · simp only [v, ite_eq_right h, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  · rw [submass]; apply (sum_le_sum (s := S) (fun y _ ↦ le_max_right 0 (v y))).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ ↦ le_max_left ..)

/-- **Extraction controlled by the source's top advice mass.**
Let $e\ge0$, and suppose every output event has a reconstructing advice pool of size at
most $K$. Put $H_K$ equal to the total weight of the $K$ heaviest truth tables. For $m>0$
outputs the extracted law is within $e+(1-1/m-e)_+H_K$ of uniform. Only normalized source
weights are assumed; in particular, the source need not be flat.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Theorem 7.73 and discussion, pp. 267–268;
the proof sketch uses a uniform atom cap. The top-mass bound with the finite output-alphabet
coefficient is proved here. -/
theorem weighted {n d m K : ℕ} [NeZero d] [NeZero m] {Z : Type*}
    {G : (Fin n → Bool) → Fin d → Fin m} {A : Finset (Fin m) → Finset Z}
    {R : Finset (Fin m) → Z → Fin n → ℝ} {e : ℝ} (he : 0 ≤ e) (hr : Reconstructs G e A R)
    (hK : ∀ T, (A T).card ≤ K) (p : (Fin n → Bool) → ℝ) (hp : ∀ f, 0 ≤ p f) (ht : ∑ f, p f = 1) :
    error (output G p) ≤ e + max 0 (1 - 1 / (m : ℝ) - e) * heavy p K := by
  let T := univ.filter fun y ↦ 1 / (m : ℝ) < output G p y
  have hx := (positive_event _ (normalized G p ht)).1
  change error (output G p) = (∑ y ∈ T, output G p y) - density T at hx
  rw [hx]; rcases T.eq_empty_or_nonempty with h | h
  · rw [h]
    simpa [density] using (add_nonneg he
      (mul_nonneg (le_max_left 0 (1 - 1 / (m : ℝ) - e)) (heavy_nn p K)))
  · apply (event_bound hr p hp ht T (hK T)).trans; apply add_le_add_right _ _
    apply mul_le_mul_of_nonneg_right _ (heavy_nn p K); apply max_le_max_left
    have hn : (1 : ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr h
    have := div_le_div_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) m); linarith

/-- **Advice bits give the source min-entropy conversion.**
With $2^{k_0}$ advice values and row threshold $0<e\le1$, assume that every truth table has
probability at most $2^{-(k_0+\log_2(1/e))}$. Then the output of the supplied generator on
a uniform seed has statistical error at most $2e$. The theorem places no lower bound on
output length and does not produce a generator with any particular seed length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, proof of Theorem 7.73, p. 267; this is its $(k_0+\log_2(1/e),2e)$ intermediate conversion, not the explicit construction and bit-length bounds of the theorem. -/
theorem entropy_conversion {n d m k₀ : ℕ} [NeZero d] [NeZero m]
    {G : (Fin n → Bool) → Fin d → Fin m} {e : ℝ} (he : e ∈ Set.Ioc 0 1)
    {R : Finset (Fin m) → Fin (2 ^ k₀) → Fin n → ℝ} (hr : Reconstructs G e (fun _ ↦ univ) R)
    (p : (Fin n → Bool) → ℝ) (hp : ∀ f, 0 ≤ p f) (ht : ∑ f, p f = 1)
    (hc : ∀ f, p f ≤ (2 : ℝ) ^ (-((k₀ : ℝ) + Real.logb 2 (1 / e)))) :
    error (output G p) ≤ 2 * e := by
  have hh : (2 : ℝ) ^ (-((k₀ : ℝ) + Real.logb 2 (1 / e))) = e / 2 ^ k₀ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr he.1)]
    field_simp [he.1.ne']
  have cap := heavy_cap p (2 ^ k₀) (div_nonneg he.1.le (by positivity : (0:ℝ) ≤ 2 ^ k₀))
    (fun f ↦ (hc f).trans_eq hh)
  push_cast at cap; field_simp at cap
  have H := weighted he.1.le hr (K := 2 ^ k₀) (fun _ ↦ by simp) p hp ht
  have coeff : max 0 (1 - 1 / (m : ℝ) - e) ≤ 1 := by
    apply max_le zero_le_one; linarith [he.1, show 0 ≤ 1 / (m : ℝ) by positivity]
  linarith only [H, cap, mul_le_mul_of_nonneg_right coeff (heavy_nn p (2 ^ k₀))]

/-- **Sharpness for a realizable singleton excess.**
Suppose there is a seed row with all event excesses at most $e\ge0$ and with excess exactly
$e$ on one label $y_0$. For every source and $K$ there is a generator with at most $K$
permitted advice values attaining $e+(1-1/m-e)H_K$. It sends the heaviest tables entirely
to $y_0$ and uses the baseline row elsewhere. This is a worst-case equality over supplied
generators; an arbitrary given generator need not attain it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, pp. 267–268;
the source uses advice counting for a sufficient extraction guarantee. The saturating finite
generator and equality for a prescribed source are constructed here. -/
theorem sharp {n d m : ℕ} [NeZero d] [NeZero m] (K : ℕ) {e : ℝ} (he : 0 ≤ e)
    (p : (Fin n → Bool) → ℝ) (hp : ∀ f, 0 ≤ p f) (ht : ∑ f, p f = 1)
    (g : Fin d → Fin m) (y₀ : Fin m) (base : ∀ T, rate g T ≤ (T.card : ℝ) / m + e)
    (sat : rate g {y₀} = 1 / (m : ℝ) + e) :
    ∃ (G : (Fin n → Bool) → Fin d → Fin m) (read : Fin K → Fin n → Bool),
      Reconstructs G e (fun _ ↦ univ) (fun _ z i ↦ if read z i then 1 else 0) ∧
      error (output G p) = e + (1 - 1 / (m : ℝ) - e) * heavy p K := by
  obtain ⟨S, hk, hS⟩ := heaviest p K
  let G (f : Table n) : Fin d → Fin m := if f ∈ S then fun _ ↦ y₀ else g
  obtain ⟨enc⟩ : Nonempty (S ↪ Fin K) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  let read := Function.extend enc (fun w : S ↦ w.val) (fun _ _ ↦ false)
  have hr : Reconstructs G e (fun _ ↦ univ) (fun _ z i ↦ if read z i then 1 else 0) := by
    intro T f h
    have hf : f ∈ S := by
      by_contra hn; simp only [G, ite_eq_right hn] at h; exact (base T).not_gt h
    let w : S := ⟨f, hf⟩
    refine ⟨enc w, mem_univ _, fun i ↦ ?_⟩
    change (if read (enc w) i then (1 : ℝ) else 0) ∈ _ ∧ _
    simp only [read, enc.injective.extend_apply]
    cases hbit : f i <;> norm_num [w, hbit]
  refine ⟨G, read, hr, le_antisymm ?_ ?_⟩
  · have H := weighted he hr (K := K) (fun _ ↦ by simp) p hp ht
    have hc' : 0 ≤ 1 - 1 / (m : ℝ) - e := by linarith [rate_le_one g {y₀}, sat]
    rwa [max_eq_right hc'] at H
  · have rate_eq (f : Table n) : rate (G f) {y₀} =
        (1 / (m : ℝ) + e) + if f ∈ S then 1 - 1 / (m : ℝ) - e else 0 := by
      by_cases H : f ∈ S
      · simp [G, H, rate, NeZero.ne d]
      · simp only [G, ite_eq_right H, sat, add_zero]
    have hval : output G p y₀ = 1 / (m : ℝ) + e + (∑ f ∈ S, p f) * (1 - 1 / (m : ℝ) - e) := by
      simp only [output, rate_eq, mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_mul, ht,
        one_mul, sum_ite_mem, univ_inter]
    have H := (positive_event _ (normalized G p ht)).2 {y₀}
    simp only [sum_singleton, card_singleton, Nat.cast_one, hval] at H; rw [hS]; linarith

/-- **Necessary and sufficient source concentration at zero threshold.**
Take $m>0$ seed labels and $m$ output labels. Every generator reconstructible at zero row
threshold with $K$ advice choices has error at most $b$ under a fixed source exactly when
$(1-1/m)H_K\le b$. This is a uniform guarantee over generators, not a necessary condition
on a source for extraction by one particular generator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Theorem 7.73, pp. 267–268; the book gives a sufficient min-entropy threshold. This worst-case converse at zero distinguishing threshold is proved here. -/
theorem universal_iff {n m : ℕ} [NeZero m] (K : ℕ) (p : (Fin n → Bool) → ℝ)
    (hp : ∀ f, 0 ≤ p f) (ht : ∑ f, p f = 1) (b : ℝ) :
    (∀ (G : (Fin n → Bool) → Fin m → Fin m) (R : Finset (Fin m) → Fin K → Fin n → ℝ),
      Reconstructs G 0 (fun _ ↦ univ) R → error (output G p) ≤ b) ↔
      (1 - 1 / (m : ℝ)) * heavy p K ≤ b := by
  have exactRow (T : Finset (Fin m)) : rate id T = density T := by simp [rate, density]
  constructor
  · intro H
    obtain ⟨G, read, hr, he⟩ := sharp (m := m) K (e := 0) le_rfl p hp ht id (0 : Fin m)
      (fun T ↦ by rw [exactRow, add_zero]) (by simp [exactRow, density])
    have hh := H G _ hr; rwa [he, zero_add, sub_zero] at hh
  · intro H G R hr
    have hu : 1 / (m : ℝ) ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos m))).mpr
      (by simpa using (show (1 : ℝ) ≤ m by exact_mod_cast NeZero.pos m))
    have hh := weighted (K := K) le_rfl hr (fun _ ↦ by simp) p hp ht
    rw [sub_zero, max_eq_right (sub_nonneg.mpr hu), zero_add] at hh; exact hh.trans H

end InformationTheory.AdviceExtraction
