/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An exact profile of next-bit prediction advantages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, pp. 227–228.
Vadhan proves equivalence up to loss in advantage for computationally bounded tests. The exact
unrestricted optimal-event and predictor identities on a finite distribution are established here
without circuit-size or efficiency claims. -/

public section

namespace InformationTheory.PrefixPrediction

open Finset

private abbrev W (n : ℕ) := Fin n → Bool

/-- **Prefix cylinder mass.**
For a mass table on $n$ bits, add the masses of words beginning with the specified bit list.
No division by the probability of that prefix is involved, including when it is impossible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Definition 7.15, p. 227; predictors there see a prefix. Its marginal mass is defined here by summing a finite word table. -/
@[expose] noncomputable def cylinder {n : ℕ} (p : (Fin n → Bool) → ℝ) (u : List Bool) :=
  ∑ w, if (List.ofFn w).take u.length = u then p w else 0

/-- **Real-prefix, fair-suffix hybrid.**
Hybrid $i$ preserves the first $i$ bits of the given word law and makes all remaining bits
independently fair. Each extension of a prefix gets an equal share of its mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, proof of Proposition 7.16, p. 228; the book defines the hybrid by concatenation. Here each full word is assigned its exact hybrid mass. -/
@[expose] noncomputable def hybrid {n : ℕ} (p : (Fin n → Bool) → ℝ) (i : ℕ) (w : Fin n → Bool) :=
  cylinder p ((List.ofFn w).take i) / 2 ^ (n - i)

/-- **Coordinate imbalance.**
At zero-based index $i<n$, sum half the absolute difference between the two child masses at
each length-$i$ prefix. This is an unconditional quantity: a null prefix contributes zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, pp. 227–228; the source uses a uniform advantage bound. This per-index imbalance is defined here. -/
@[expose] noncomputable def advantage {n : ℕ} (p : (Fin n → Bool) → ℝ) (i : ℕ) :=
  (∑ u : Fin i → Bool,
    |cylinder p (List.ofFn u ++ [true]) - cylinder p (List.ofFn u ++ [false])|) / 2

/-- **Mass-majority predictor.**
Predict true if the true extension has strictly greater mass, and false otherwise. This
choice needs the law but never conditions on a null event; all ties go to false.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Definition 7.15, p. 227; the book quantifies over time-bounded predictors. This unrestricted rule is chosen from the two marginal masses. -/
@[expose] noncomputable def best {n : ℕ} (p : (Fin n → Bool) → ℝ) (u : List Bool) :=
  decide (cylinder p (u ++ [false]) < cylinder p (u ++ [true]))

/-- **Next-bit success event on complete words.**
The test accepts exactly when the supplied prefix rule predicts the bit at zero-based index
$i<n$. At out-of-range indices the comparison uses false; no theorem needs that convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, proof of Proposition 7.16, p. 228; this is the prediction-equality test, without a gate-count restriction. -/
@[expose] def hit {n : ℕ} (i : ℕ) (P : List Bool → Bool) (w : Fin n → Bool) : Bool :=
  decide (P ((List.ofFn w).take i) = ((List.ofFn w)[i]?).getD false)

/-- **Test acceptance mass.**
Sum $p$ over all inputs where the Boolean test is true. For a probability table this is the
probability of acceptance, with no computational bound on the test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, pp. 227–228; the acceptance gaps of the proof are expressed here as exact finite sums. -/
@[expose] noncomputable def accept {α : Type*} [Fintype α] (p : α → ℝ) (T : α → Bool) :=
  ∑ w, if T w then p w else 0

/-- **Statistical distance of finite mass tables.**
Use half the sum of absolute mass differences. For equally normalized laws this is the
maximum advantage of an unrestricted Boolean test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, p. 227; here all finite tests are allowed instead of the time-bounded class in the source. -/
@[expose] noncomputable def distance {α : Type*} [Fintype α] (p q : α → ℝ) :=
  (∑ w, |p w - q w|) / 2

private def word {i s : ℕ} (u : W i) (b : Bool) (v : W s) := Fin.append u (Fin.cons b v)
private lemma expand {i s : ℕ} (f : W (i + (s + 1)) → ℝ) :
    ∑ w, f w = ∑ u, ∑ b, ∑ v, f (word u b v) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv i (s + 1)) f, Fintype.sum_prod_type]
  apply sum_congr rfl; intro u _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) ↦ Bool)) _, Fintype.sum_prod_type]; rfl

private lemma word_list {i s : ℕ} (u : W i) (b : Bool) (v : W s) :
    List.ofFn (word u b v) = List.ofFn u ++ b :: List.ofFn v := by
  rw [List.ofFn_add]; simp [word, Fin.append_right]

private lemma view {i s : ℕ} (u : W i) (b : Bool) (v : W s) :
    (List.ofFn (word u b v)).take i = List.ofFn u ∧
    (List.ofFn (word u b v)).take (i + 1) = List.ofFn u ++ [b] ∧
    (List.ofFn (word u b v))[i]? = some b := by
  rw [word_list]; simp [List.take_append]

private noncomputable abbrev child {i s : ℕ} (p : W (i + (s + 1)) → ℝ) (u : W i) (b : Bool) :=
  cylinder p (List.ofFn u ++ [b])
private lemma child_eq {i s : ℕ} (p : W (i + (s + 1)) → ℝ) (u : W i) (b : Bool) :
    child p u b = ∑ v : W s, p (word u b v) := by
  have inj (v : W i) (c : Bool) : List.ofFn v ++ [c] = List.ofFn u ++ [b] ↔ v = u ∧ c = b := by
    constructor
    · intro H; simpa using List.append_inj H (by simp)
    · rintro ⟨rfl, rfl⟩; rfl
  unfold child cylinder; rw [expand]; simp only [List.length_append, List.length_ofFn,
    List.length_singleton, (view ..).2.1, inj, ite_and]
  simp [sum_ite_irrel]

private lemma parent_eq {i s : ℕ} (p : W (i + (s + 1)) → ℝ) (u : W i) :
    cylinder p (List.ofFn u) = child p u true + child p u false := by
  unfold cylinder; rw [expand]; simp only [List.length_ofFn, (view ..).1, List.ofFn_inj]
  simp [child_eq]

private lemma pairsum {i s : ℕ} (p : W (i + (s + 1)) → ℝ) :
    (∑ u : W i, (child p u true + child p u false)) = ∑ w, p w := by
  rw [expand p]; simp [child_eq]

private lemma score {i s : ℕ} (p : W (i + (s + 1)) → ℝ) (P : List Bool → Bool) :
    accept p (hit i P) = ∑ u, child p u (P (List.ofFn u)) := by
  unfold accept; rw [expand]; apply sum_congr rfl; intro u _
  simp only [hit, (view ..).1, (view ..).2.2, Option.getD_some, decide_eq_true_eq]
  simp [sum_ite_irrel, child_eq]

private lemma local_best {i s : ℕ} (p : W (i + (s + 1)) → ℝ) (u : W i) :
    child p u (best p (List.ofFn u)) =
      ((child p u true + child p u false) + |child p u true - child p u false|) / 2 := by
  by_cases H : child p u false < child p u true
  · rw [show best p (List.ofFn u) = true from decide_eq_true H, abs_of_nonneg (sub_nonneg.mpr H.le)]
    ring
  · rw [show best p (List.ofFn u) = false from decide_eq_false H,
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt H))]; ring

/-- **Exact optimal probability of predicting the next bit.**
For each proper index of a normalized word law, the mass-majority rule succeeds with
probability one half plus the coordinate imbalance. No deterministic prefix rule succeeds
more often. The statement uses joint masses rather than conditional probabilities on null sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Definition 7.15 and Proposition 7.16, p. 227;
the source bounds success for efficient predictors. The attained unrestricted optimum for each
coordinate is proved here. -/
theorem optimal {n : ℕ} (p : (Fin n → Bool) → ℝ) (hn : ∑ w, p w = 1) {i : ℕ} (hi : i < n) :
    accept p (hit i (best p)) = 1 / 2 + advantage p i ∧
      ∀ P, accept p (hit i P) ≤ accept p (hit i (best p)) := by
  obtain ⟨s, hs⟩ : ∃ s, n = i + (s + 1) := ⟨n - (i + 1), by omega⟩; subst n
  refine ⟨?_, fun P ↦ ?_⟩
  · simp only [score, local_best, ← sum_div]
    rw [sum_add_distrib, pairsum, hn]; unfold advantage child
    ring
  · rw [score, score]; apply sum_le_sum; intro u _; rw [local_best]
    cases P (List.ofFn u) <;> linarith only [le_abs_self (child p u true - child p u false),
      neg_le_abs (child p u true - child p u false)]

/-- **Exact loss from disagreeing with a majority prediction.**
A competing deterministic rule loses exactly the sum of the absolute child-mass differences
at the prefixes where it disagrees with the mass-majority rule. In particular, its answers
on tied prefixes, including impossible ones, never affect optimality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Definition 7.15, p. 227; the definition measures next-bit success. This exact regret identity for unrestricted rules is proved here. -/
theorem regret {n : ℕ} (p : (Fin n → Bool) → ℝ) {i : ℕ} (hi : i < n) (P : List Bool → Bool) :
    accept p (hit i (best p)) - accept p (hit i P) = ∑ u : Fin i → Bool,
      if P (List.ofFn u) = best p (List.ofFn u) then 0 else
        |cylinder p (List.ofFn u ++ [true]) - cylinder p (List.ofFn u ++ [false])| := by
  obtain ⟨s, rfl⟩ : ∃ s, n = i + (s + 1) := ⟨n - (i + 1), by omega⟩
  rw [score, score, ← sum_sub_distrib]; apply sum_congr rfl; intro u _
  by_cases H : child p u false < child p u true
  · rw [show best p (List.ofFn u) = true from decide_eq_true H, abs_of_nonneg (sub_nonneg.mpr H.le)]
    cases P (List.ofFn u) <;> simp [child]
  · rw [show best p (List.ofFn u) = false from decide_eq_false H,
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt H))]
    cases P (List.ofFn u) <;> simp [child]

private lemma values {i s : ℕ} (p : W (i + (s + 1)) → ℝ) (u : W i) (b : Bool) (v : W s) :
    hybrid p i (word u b v) = (child p u true + child p u false) / (2 ^ s * 2) ∧
    hybrid p (i + 1) (word u b v) = child p u b / 2 ^ s := by
  simp only [hybrid, (view u b v).1, (view u b v).2.1, parent_eq, Nat.add_sub_cancel_left,
    show i + (s + 1) - (i + 1) = s by omega, pow_succ]; exact ⟨trivial, trivial⟩

private lemma copies (s : ℕ) (x : ℝ) : ∑ _ : W s, x / 2 ^ s = x := by
  simp [nsmul_eq_mul]; field_simp

private lemma balanced (a b : ℝ) (c : Bool) :
    |(if c then a else b) - (a + b) / 2| = |a - b| / 2 := by
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [show b - (a + b) / 2 = -(a - b) / 2 by ring, abs_div, abs_neg]; norm_num
  · rw [show a - (a + b) / 2 = (a - b) / 2 by ring, abs_div]; norm_num

/-- **Distance of consecutive hybrids.**
For any coordinate $i<n$, the variation distance between hybrids retaining $i+1$ and $i$
bits equals the optimal prediction advantage at that coordinate for a normalized law.
Every continuation of a given prefix carries the same absolute increment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, proof of Proposition 7.16, pp. 228–229;
the book studies adjacent gaps for a given test. Their unrestricted statistical distance is
evaluated exactly here. -/
theorem adjacent {n : ℕ} (p : (Fin n → Bool) → ℝ) {i : ℕ} (hi : i < n) :
    distance (hybrid p (i + 1)) (hybrid p i) = advantage p i := by
  obtain ⟨s, hs⟩ : ∃ s, n = i + (s + 1) := ⟨n - (i + 1), by omega⟩; subst n
  unfold distance advantage; congr 1; rw [expand]; apply sum_congr rfl; intro u _
  let a := child p u true; let f := child p u false
  have eq (b : Bool) (v : W s) : |hybrid p (i + 1) (word u b v) - hybrid p i (word u b v)| =
      (|a - f| / 2) / 2 ^ s := by
    rw [(values p u b v).1, (values p u b v).2]
    have h : child p u b = if b then a else f := by cases b <;> rfl
    rw [h]; change |(if b then a else f) / 2 ^ s - (a + f) / (2 ^ s * 2)| = _
    rw [mul_comm (2 ^ s : ℝ) 2, ← div_div, ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s), balanced]
  simp only [eq, copies, Fintype.sum_bool]; change |a - f| / 2 + |a - f| / 2 = _; ring

/-- **Uniform reference law on full words.**
On $n$ bits every word has mass $2^{-n}$, also for the unique empty word when $n=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, pp. 227–228; here the reference distribution is written as its finite mass table. -/
@[expose] noncomputable def uniform (n : ℕ) (_ : Fin n → Bool) : ℝ := 1 / 2 ^ n

private lemma ends {n : ℕ} (p : W n → ℝ) (hn : ∑ w, p w = 1) :
    hybrid p 0 = uniform n ∧ hybrid p n = p := by
  constructor <;> funext w
  · simp [hybrid, cylinder, hn, uniform]
  · have H (v : W n) : (List.ofFn v).take n = List.ofFn v :=
      List.take_of_length_le (by simp)
    simp [hybrid, cylinder, H]

/-- **Hybrids preserve probability normalization.**
If the input masses are nonnegative and sum to one, so do the masses after any suffix is
replaced by independent fair bits. This includes both endpoint laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, proof of Proposition 7.16, p. 228; the hybrids there are random words. Here normalization is checked for the explicit mass formula. -/
theorem hybrid_law {n : ℕ} (p : (Fin n → Bool) → ℝ) (hp : ∀ w, 0 ≤ p w) (hn : ∑ w, p w = 1)
    (i : ℕ) (hi : i ≤ n) : (∀ w, 0 ≤ hybrid p i w) ∧ ∑ w, hybrid p i w = 1 := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · unfold hybrid cylinder; apply div_nonneg _ (by positivity); apply sum_nonneg
    intro x _; split_ifs <;> first | exact hp x | exact le_rfl
  rcases eq_or_lt_of_le hi with rfl | H
  · rwa [(ends p hn).2]
  obtain ⟨s, rfl⟩ : ∃ s, n = i + (s + 1) := ⟨n - (i + 1), by omega⟩
  rw [expand]; simp only [(values ..).1, mul_comm (2 ^ s : ℝ) 2, ← div_div, copies,
    Fintype.sum_bool]; simpa only [add_halves] using (pairsum p).trans hn

private lemma chosen {i s : ℕ} (r : W (i + (s + 1)) → ℝ) (P : List Bool → Bool)
    (c : W i → Bool → ℝ) (hr : ∀ u b v, r (word u b v) = c u b / 2 ^ s) :
    accept r (hit i P) = ∑ u, c u (P (List.ofFn u)) := by
  unfold accept; rw [expand]; apply sum_congr rfl; intro u _
  simp only [hit, (view ..).1, (view ..).2.2, Option.getD_some, decide_eq_true_eq, hr,
    sum_ite_irrel, copies, sum_const_zero]; simp

/-- **A single prefix test realizes both prediction gaps.**
Testing the mass-majority prediction on the next bit gives the same signed advantage for the
full law against uniform as for the two neighboring hybrids. On the adjacent pair the test
therefore attains their entire distance. Against uniform another test can do better.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, proof of Proposition 7.16, p. 228; the source converts a predictor to a test. Here its exact signed gaps are computed for the optimizing prefix rule. -/
theorem witness {n : ℕ} (p : (Fin n → Bool) → ℝ) (hn : ∑ w, p w = 1) {i : ℕ} (hi : i < n) :
    let T := hit i (best p)
    accept p T - accept (uniform n) T = advantage p i ∧
    accept (hybrid p (i + 1)) T - accept (hybrid p i) T = advantage p i := by
  obtain ⟨s, hs⟩ : ∃ s, n = i + (s + 1) := ⟨n - (i + 1), by omega⟩; subst n
  intro T; have first : accept p T = 1 / 2 + advantage p i := (optimal p hn hi).1
  have before : accept (hybrid p i) T = 1 / 2 := by
    rw [chosen _ (best p) (fun u _ ↦ (child p u true + child p u false) / 2) (fun u b v ↦ ?_),
      ← sum_div, pairsum, hn]
    rw [(values p u b v).1, div_div, mul_comm (2 : ℝ)]
  have after : accept (hybrid p (i + 1)) T = accept p T := by
    rw [chosen _ (best p) (child p) (fun u b v ↦ (values p u b v).2)]; exact (score p _).symm
  have fair : accept (uniform (i + (s + 1))) T = 1 / 2 := by
    rw [chosen _ (best p) (fun (_ : W i) _ ↦ (1 / 2 : ℝ) / 2 ^ i) _]
    · exact copies i (1 / 2)
    · intro u b v; simp [uniform, pow_add, pow_succ, div_div]; ring
  constructor <;> linarith

/-- **Attained full-word test distance.**
For two equal-total tables on a finite set, every Boolean acceptance gap has absolute value at
most half of the total absolute mass difference. Selecting exactly the positive mass differences
achieves this distance as a signed gap, even in the presence of zero masses or ties.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, pp. 227–228; the source considers bounded tests. Here the unrestricted optimum is attained by the positive-difference event. -/
theorem test_distance {α : Type*} [Fintype α] (p q : α → ℝ) (h : ∑ x, p x = ∑ x, q x) :
    (∀ T, |accept p T - accept q T| ≤ distance p q) ∧
    let T x := decide (q x < p x)
    accept p T - accept q T = distance p q := by
  have signed (a b : α → ℝ) (H : ∑ x, a x = ∑ x, b x) (T : α → Bool) :
      accept a T - accept b T ≤ distance a b := by
    have hz : ∑ x, (a x - b x) = 0 := by rw [sum_sub_distrib, H, sub_self]
    rw [distance, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← add_zero (∑ x, |a x - b x|),
      ← hz, ← sum_add_distrib, accept, accept, ← sum_sub_distrib, sum_mul]
    apply sum_le_sum; intro x _; split_ifs <;> linarith only [le_abs_self (a x - b x),
      neg_le_abs (a x - b x)]
  refine ⟨fun T ↦ abs_le.mpr ⟨?_, signed p q h T⟩, ?_⟩
  · have hh := signed q p h.symm T
    have sym : distance q p = distance p q := by unfold distance; simp_rw [abs_sub_comm (q _) (p _)]
    rw [sym] at hh; linarith
  · intro T; have hz : ∑ x, (p x - q x) = 0 := by rw [sum_sub_distrib, h, sub_self]
    rw [distance, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← add_zero (∑ x, |p x - q x|),
      ← hz, ← sum_add_distrib, accept, accept, ← sum_sub_distrib, sum_mul]
    apply sum_congr rfl; intro x _; by_cases H : q x < p x
    · simp [T, H, abs_of_nonneg (sub_nonneg.mpr H.le)]; ring
    · simp [T, H, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt H))]

private lemma triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    distance p r ≤ distance p q + distance q r := by
  unfold distance; rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ abs_sub_le (p x) (q x) (r x)) (by norm_num)

/-- **Distance to uniform lies between the largest and the total advantage.**
For a normalized law on $n$ bits, every coordinate advantage is at most the full-word
statistical distance. That distance is in turn at most the sum of all $n$ advantages.
Thus different coordinate predictions need not combine without cancellation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, pp. 227–229;
the source gives a computational converse with loss $n\varepsilon$. Here the upper bound sums the
individual unrestricted optima. -/
theorem sandwich {n : ℕ} (p : (Fin n → Bool) → ℝ) (hn : ∑ w, p w = 1) :
    (∀ i < n, advantage p i ≤ distance p (uniform n)) ∧
    distance p (uniform n) ≤ ∑ i ∈ range n, advantage p i := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have h := (test_distance p (uniform n) (hn.trans (copies n 1).symm)).1 (hit i (best p))
    rw [(witness p hn hi).1] at h; exact (le_abs_self _).trans h
  · have chain (k : ℕ) (hk : k ≤ n) : distance (hybrid p k) (uniform n) ≤
        ∑ i ∈ range k, advantage p i := by
      induction k with
      | zero => simp [(ends p hn).1, distance]
      | succ k ih =>
        rw [sum_range_succ, add_comm (∑ i ∈ range k, advantage p i)]
        apply (triangle _ (hybrid p k) _).trans
        rw [adjacent p (by omega : k < n)]; exact add_le_add_right (ih (by omega)) _
    simpa [(ends p hn).2] using chain n le_rfl

end InformationTheory.PrefixPrediction
