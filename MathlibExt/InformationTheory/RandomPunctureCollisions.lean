/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Pi
public import MathlibExt.Probability.Distributions.Hypergeometric
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic

/-!
# Collisions after retaining a uniform fixed-size set of coordinates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and Proposition 5.5(1), pp. 133–134.
Vadhan gives a relative distance definition and a unique-decoding threshold for fixed encodings
and open balls with integral radius parameter. The finite without-replacement laws and collision
probabilities here are computed separately. -/

@[expose] public section

namespace InformationTheory.Puncture

open Finset
variable {I J A : Type*} [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J] [DecidableEq A]

/-- **Retain the selected coordinates of every encoded label.**
For each label $i$ this is Mathlib's restriction `T.restrict (C i)` of the encoding to $T$.
The output coordinates are indexed by members of $T$, not by the original ambient type.
Nothing requires the input encoder to be injective, and labels are never merged in counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; the restricted encoding is the operation analyzed here. -/
abbrev restrict (C : I → J → A) (T : Finset J) (i : I) : T → A := T.restrict (C i)

/-- **Disagreement support of a pair of labels.**
Collect the original coordinates at which the two encoded symbols differ. Its cardinality
is the absolute Hamming distance and its intersection with $T$ controls puncturing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; this records mismatch positions rather than only their relative frequency. -/
def support (C : I → J → A) (p : I × I) := univ.filter fun j ↦ C p.1 j ≠ C p.2 j

private abbrev masks (J : Type*) [Fintype J] (s : ℕ) := (univ : Finset J).powersetCard s
private abbrev pairs (I : Type*) [Fintype I] [LinearOrder I] :=
  (univ : Finset (I × I)).filter fun p ↦ p.1 < p.2

omit [LinearOrder I] [Fintype I] in
/-- **Retained distance is the size of a support intersection.**
For any fixed set of coordinates, count its intersection with the original disagreement
set. Zero is equivalent to equality as functions on the retained coordinate subtype.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; this exact identity converts the Hamming definition to subset sampling. -/
theorem retained (C : I → J → A) (T : Finset J) (p : I × I) :
    hammingDist (restrict C T p.1) (restrict C T p.2) = (T ∩ support C p).card := by
  unfold hammingDist; apply card_nbij Subtype.val
  · intro j hj; exact mem_inter.mpr ⟨j.property, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩⟩
  · exact Subtype.val_injective.injOn
  · intro j hj; obtain ⟨hT, hD⟩ := mem_inter.mp hj
    exact ⟨⟨j, hT⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hD).2⟩, rfl⟩

/-- **Hypergeometric distance counts without replacement.**
For support $D$ and $s$ retained coordinates, the number of masks retaining exactly $j$
disagreements is $\binom{|D|}j\binom{n-|D|}{s-j}$ if $j\le s$, and zero otherwise.
Dividing by $\binom ns$ gives the probability for $s\le n$. The guard matters because
natural subtraction alone would replace a negative lower binomial index by zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; the hypergeometric puncturing identity is a finite counting result derived here. -/
theorem hypergeom (D : Finset J) (s j : ℕ) :
    (((univ : Finset J).powersetCard s).filter fun T ↦ (T ∩ D).card = j).card =
      if j ≤ s then D.card.choose j * (Fintype.card J - D.card).choose (s - j) else 0 := by
  split_ifs with hj
  · rw [← card_compl, ← card_powersetCard, ← card_powersetCard, ← card_product]
    have split (T : Finset J) : (T ∩ D) ∪ (T \ D) = T := by ext; simp
    apply card_nbij (fun T ↦ (T ∩ D, T \ D))
    · intro T hT; obtain ⟨hs, he⟩ := mem_filter.mp hT
      rw [mem_powersetCard] at hs; apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩, mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro x hx; exact mem_compl.mpr (mem_sdiff.mp hx).2
      · change (T \ D).card = s - j; have H := card_sdiff_add_card_inter T D; omega
    · intro T _ U _ he
      exact (split T).symm.trans
        ((congrArg (fun p : Finset J × Finset J ↦ p.1 ∪ p.2) he).trans (split U))
    · rintro ⟨U, V⟩ hUV; obtain ⟨hu, hv⟩ := mem_product.mp hUV
      obtain ⟨hU, cU⟩ := mem_powersetCard.mp hu; obtain ⟨hV, cV⟩ := mem_powersetCard.mp hv
      have dis : Disjoint U V := disjoint_left.mpr fun x hx h ↦ (mem_compl.mp (hV h)) (hU hx)
      have inc (x : J) : (x ∈ U → x ∈ D) ∧ (x ∈ V → x ∉ D) :=
        ⟨fun h ↦ hU h, fun h ↦ mem_compl.mp (hV h)⟩
      have e1 : (U ∪ V) ∩ D = U := by ext x; have := inc x; simp only [mem_union, mem_inter]; tauto
      have e2 : (U ∪ V) \ D = V := by ext x; have := inc x; simp only [mem_union, mem_sdiff]; tauto
      exact ⟨U ∪ V, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_union_of_disjoint dis, cU, cV]; omega⟩,
        (congrArg Finset.card e1).trans cU⟩, Prod.ext e1 e2⟩
  · apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro T hT h
    have c := (mem_powersetCard.mp hT).2
    have H := card_le_card (inter_subset_left (s₁ := T) (s₂ := D)); omega

/-- **Number of violating unordered label pairs.**
Orient a pair by its smaller label, so each pair of distinct labels occurs exactly once.
Count the pairs at retained distance strictly below $d$. At $d=1$ this counts collisions;
at $d=0$ it is always zero, even for a noninjective encoder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134;
these counts keep track of simultaneous obstructions rather than only the minimum distance. -/
def violations (C : I → J → A) (T : Finset J) (d : ℕ) :=
  ((univ.filter fun p : I × I ↦ p.1 < p.2).filter fun p ↦ (T ∩ support C p).card < d).card

/-- **Vanishing of the counter is the labeled distance condition.**
For a fixed mask, zero violations means all different labels have distance at least $d$.
In particular, zero collisions is exactly injectivity of the punctured encoder, regardless
of whether the original labels were already distinct as codewords.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134;
this identifies the finite obstructions after puncturing, retaining label multiplicity. -/
theorem no_violations (C : I → J → A) (T : Finset J) (d : ℕ) :
    (violations C T d = 0 ↔ ∀ i j, i ≠ j → d ≤ hammingDist (restrict C T i) (restrict C T j)) ∧
    (violations C T 1 = 0 ↔ Function.Injective (restrict C T)) := by
  have E (k : ℕ) : violations C T k = 0 ↔
      ∀ i j, i ≠ j → k ≤ hammingDist (restrict C T i) (restrict C T j) := by
    rw [violations, card_eq_zero, filter_eq_empty_iff]; constructor
    · intro h i j hij
      have low (a b : I) (hab : a < b) := (not_lt.mp (h (x := (a, b)) (by simp [hab])))
      rcases lt_or_gt_of_ne hij with hl | hl
      · exact (retained C T (i, j)).symm ▸ low _ _ hl
      · rw [hammingDist_comm]; exact (retained C T (j, i)).symm ▸ low _ _ hl
    · intro h p hp; exact not_lt.mpr ((retained C T p) ▸ h _ _ (mem_filter.mp hp).2.ne)
  refine ⟨E d,?_⟩; rw [E]; simp only [Nat.one_le_iff_ne_zero, hammingDist_ne_zero]
  exact ⟨fun h i j e ↦ by_contra fun hn ↦ h _ _ hn e, fun h i j he e ↦ he (h e)⟩

/-- **Number of masks violating a target for one pair.**
For support size $h$, length $n$ and sample size $s$, sum the hypergeometric counts below
$d$. A cutoff of zero gives an empty sum; an oversized cutoff includes all feasible
retained distances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; this counts puncture masks, not error words in a Hamming ball. -/
def tail (n s h d : ℕ) := ∑ j ∈ range d, if j ≤ s then h.choose j * (n - h).choose (s - j) else 0

/-- **Exact first moment at every distance threshold.**
Summing the violating-pair count over all size-$s$ masks gives the sum of the per-pair
hypergeometric tails. This unnormalized identity remains valid when there are no masks;
for $s\le n$, dividing by their count gives the uniform expectation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134; this first moment for arbitrary retained distance is a derived finite result. -/
theorem total (C : I → J → A) (s d : ℕ) :
    (∑ T ∈ (univ : Finset J).powersetCard s, violations C T d) =
      ∑ p ∈ univ.filter (fun p : I × I ↦ p.1 < p.2),
        tail (Fintype.card J) s (support C p).card d := by
  simp only [violations, card_filter]; rw [sum_comm]; apply sum_congr rfl; intro p _
  have eq (T : Finset J) : (if (T ∩ support C p).card < d then 1 else 0) =
      ∑ j ∈ range d, if (T ∩ support C p).card = j then 1 else 0 := by simp
  simp_rw [eq]; rw [sum_comm]; unfold tail; apply sum_congr rfl; intro j _
  simpa only [sum_boole, Nat.cast_id] using hypergeom (support C p) s j

omit [DecidableEq J] in
/-- **When a fixed-size puncture preserving distance exists.**
If the sum of hypergeometric violation counts is smaller than the number of size-$s$
masks, at least one such mask retains distance $d$ between every pair of different labels.
The sufficient inequality is strict; this is an existence result, not a fast mask finder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134;
the mask-existence criterion below is derived by counting and is not the source proposition. -/
theorem exists_good (C : I → J → A) (s d : ℕ)
    (h : (∑ p ∈ univ.filter (fun p : I × I ↦ p.1 < p.2),
      tail (Fintype.card J) s (support C p).card d) <
      (Fintype.card J).choose s) : ∃ T : Finset J, T.card = s ∧ ∀ i j, i ≠ j →
        d ≤ hammingDist (restrict C T i) (restrict C T j) := by
  let : DecidableEq J := Classical.decEq J
  rw [← total] at h
  have H : (∑ T ∈ masks J s, violations C T d) < ∑ _T ∈ masks J s, 1 := by simpa using h
  obtain ⟨T, hT, lt⟩ := exists_lt_of_sum_lt H
  exact ⟨T, (mem_powersetCard.mp hT).2, (no_violations C T d).1.mp (by omega)⟩

private abbrev miss (D T : Finset J) : ℝ := if (T ∩ D).card = 0 then 1 else 0
private lemma miss_avg (D : Finset J) (s : ℕ) :
    (masks J s).expect (miss D) =
      ProbabilityTheory.hypergeometricReal (Fintype.card J) D.card s 0 := by
  simp only [expect_eq_sum_div_card, miss, sum_boole, hypergeom, Nat.zero_le, ite_true,
    Nat.choose_zero_right, one_mul, Nat.sub_zero, card_powersetCard, card_univ,
    ProbabilityTheory.hypergeometricReal, Nat.cast_one]
omit [Fintype J] in
private lemma hit_union (D E T : Finset J) : miss D T * miss E T = miss (D ∪ E) T := by
  simp only [miss, card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_union_right]
  split_ifs <;> simp_all

/-- **Collision mean, second raw moment and variance.**
Let $X$ count unordered pairs of distinct labels that agree on a uniformly chosen mask of
$s\le n$ coordinates, where $n$ is the length. For a support $D$ (so $|D|\le n$) write
$H(D)$ for `hypergeometricReal n |D| s 0` $=\binom{n-|D|}s/\binom ns$, the probability that the
mask misses $D$. The mean is $a=\sum_p H(D_p)$; the raw second
moment is $b=\sum_p\sum_q H(D_p\cup D_q)$ and the variance is $b-a^2$. The latter sum
uses ordered pairs of unordered pairs, including repeated pairs and pairs sharing a label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134;
the finite joint moments here count random collisions of labeled words, without assuming
independent pair tests. -/
theorem moments (C : I → J → A) (s : ℕ) (hs : s ≤ Fintype.card J) :
    let K := (univ : Finset J).powersetCard s; let P := univ.filter (fun p : I × I ↦ p.1 < p.2)
    let H := fun D : Finset J ↦ ProbabilityTheory.hypergeometricReal (Fintype.card J) D.card s 0
    let a := ∑ p ∈ P, H (support C p); let b := ∑ p ∈ P, ∑ q ∈ P, H (support C p ∪ support C q)
    let X := fun T ↦ (violations C T 1 : ℝ)
    K.expect X = a ∧ (K.expect fun T ↦ X T ^ 2) = b ∧
      (K.expect fun T ↦ (X T - a) ^ 2) = b - a ^ 2 := by
  intro K P H a b X
  have eq (T : Finset J) : X T = ∑ p ∈ P, miss (support C p) T := by
    simp only [X, violations, Nat.lt_one_iff, miss, sum_boole, P]
  have one : K.expect X = a := by
    rw [funext eq, expect_sum_comm]; exact sum_congr rfl fun p _ ↦ miss_avg _ _
  have two : (K.expect fun T ↦ X T ^ 2) = b := by
    simp only [eq, sq, sum_mul_sum, expect_sum_comm, hit_union]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ miss_avg _ _
  refine ⟨one, two,?_⟩
  have ex T : (X T - a) ^ 2 = X T ^ 2 - X T * (2 * a) + a ^ 2 := by ring
  have hn : K.Nonempty := powersetCard_nonempty.mpr (by simpa using hs)
  simp only [ex, expect_add_distrib, expect_sub_distrib, ← expect_mul, expect_const hn, one, two]
  ring

/-- **Bounds for the probability that puncturing loses injectivity.**
Put $P=\Pr[X>0]$, $a=E[X]$ and $b=E[X^2]$ for the collision count above. Then $P\le a$,
$a^2\le Pb$ and $3a-b\le2P$. The forms avoid division by zero, including when no two
labels can collide. No assumptions on how the disagreement supports overlap are needed. The
hypothesis $s\le n$ is not used by the proof: for $s>n$ there are no masks and $P$, $a$ and $b$
are all zero. It is kept because only for $s\le n$ is there a uniform law on the masks, so that
$P$, $a$ and $b$ are a probability and moments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134;
these first- and second-moment risk bounds are derived here under the fixed-size mask law. -/
theorem risk (C : I → J → A) (s : ℕ) (_hs : s ≤ Fintype.card J) :
    let K := (univ : Finset J).powersetCard s; let X := fun T ↦ (violations C T 1 : ℝ)
    let P := (K.filter (fun T ↦ ¬ Function.Injective (restrict C T))).card / (K.card : ℝ)
    let a := K.expect X; let b := K.expect fun T ↦ X T ^ 2
    P ≤ a ∧ a ^ 2 ≤ P * b ∧ 3 * a - b ≤ 2 * P := by
  classical
  intro K X P a b; let I (T : Finset J) : ℝ := if violations C T 1 = 0 then 0 else 1
  have prob : P = K.expect I := by
    dsimp only [P, I]; rw [expect_eq_sum_div_card]; congr 1
    simp only [← (no_violations C _ 1).2, card_filter, Nat.cast_sum]; apply sum_congr rfl
    intro T _; by_cases h : violations C T 1 = 0 <;> simp [h]
  have H (T : Finset J) : I T ≤ X T ∧ 3 * X T - X T ^ 2 ≤ 2 * I T ∧
      I T * X T = X T ∧ I T ^ 2 = I T := by
    dsimp [I, X]; split_ifs with h
    · simp [h]
    · have h1 : 1 ≤ violations C T 1 := Nat.one_le_iff_ne_zero.mpr h
      rcases h1.eq_or_lt with eq | ht
      · simp [← eq]; norm_num
      · have h2 : 2 ≤ (violations C T 1 : ℝ) := by exact_mod_cast ht
        refine ⟨by linarith, ?_, by simp, by simp⟩
        nlinarith [mul_nonneg (show 0 ≤ (violations C T 1 : ℝ) - 1 by linarith) (sub_nonneg.mpr h2)]
  rw [prob]; refine ⟨expect_le_expect (fun T _ ↦ (H T).1), ?_, ?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq K I X
    simp only [a, b, expect_eq_sum_div_card, div_pow, div_mul_div_comm]; rw [← sq]
    exact div_le_div_of_nonneg_right
      (by simpa only [(H _).2.2.1, (H _).2.2.2] using cs) (by positivity)
  · have E := expect_le_expect (s := K) (fun T _ ↦ (H T).2.1)
    simpa only [expect_sub_distrib, ← mul_expect] using E

/-- **All binomial collision moments from unions of disagreement supports.**
Count selections of $j$ unordered pairs which all collapse under the same mask. Avoiding
the union of their supports is necessary and sufficient, including when several pairs
are edges of a common triangle. At order zero the empty family is always contracted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and Proposition 5.5(1), pp. 133–134;
the higher-order counting identity is derived here, not stated by the source. -/
theorem joint (C : I → J → A) (s j : ℕ) :
    (∑ T ∈ (univ : Finset J).powersetCard s, (violations C T 1).choose j) =
      ∑ U ∈ (univ.filter fun p : I × I ↦ p.1 < p.2).powersetCard j,
        (Fintype.card J - (U.biUnion (support C)).card).choose s := by
  let P := pairs I; let K := masks J s
  have E (T : Finset J) : ((P.filter fun p ↦ (T ∩ support C p).card < 1).powersetCard j) =
      (P.powersetCard j).filter fun U ↦ Disjoint T (U.biUnion (support C)) := by
    ext U; simp only [mem_powersetCard, mem_filter, disjoint_biUnion_right, Nat.lt_one_iff]
    simp only [subset_iff, mem_filter, card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact ⟨fun ⟨h, c⟩ ↦ ⟨⟨fun _ hx ↦ (h hx).1, c⟩, fun _ hx ↦ (h hx).2⟩,
      fun ⟨⟨h, c⟩, g⟩ ↦ ⟨fun _ hx ↦ ⟨h hx, g _ hx⟩, c⟩⟩
  have one T : (violations C T 1).choose j =
      ((P.powersetCard j).filter fun U ↦ Disjoint T (U.biUnion (support C))).card :=
    (card_powersetCard j _).symm.trans (congrArg Finset.card (E T))
  simp_rw [one, card_filter]; rw [sum_comm]; apply sum_congr rfl; intro U _
  simp only [disjoint_iff_inter_eq_empty, ← card_eq_zero, sum_boole, Nat.cast_id]
  simpa using hypergeom (U.biUnion (support C)) s 0

/-- **Exact number of injective punctures by finite inclusion–exclusion.**
The order-$j$ contribution sums the numbers of masks collapsing each specified family of
$j$ pairs. Alternating all orders gives exactly the number of masks preserving injectivity;
there is no independence or error term. The full sum is not claimed to be cheap to compute.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.5(1), p. 134;
the source gives a decoding criterion. This union-support formula counts injective punctures
exactly. -/
theorem injective_count (C : I → J → A) (s : ℕ) :
    let P := univ.filter fun p : I × I ↦ p.1 < p.2
    ((((univ : Finset J).powersetCard s).filter fun T ↦
      Function.Injective (restrict C T)).card : ℤ) =
      ∑ j ∈ range (P.card + 1), (-1 : ℤ) ^ j *
        ∑ U ∈ P.powersetCard j, ((Fintype.card J - (U.biUnion (support C)).card).choose s : ℤ) := by
  intro P
  -- Universe: the size-`s` masks; event of a pair: the masks that collapse it.
  let S : I × I → Finset {T : Finset J // T.card = s} := fun p ↦
    univ.filter fun T ↦ Disjoint T.1 (support C p)
  have mem_inf (t : Finset (I × I)) (g : I × I → Finset {T : Finset J // T.card = s})
      (x : {T : Finset J // T.card = s}) : x ∈ t.inf g ↔ ∀ p ∈ t, x ∈ g p := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert q t _ ih => simp [inf_insert, ih]
  have count (q : Finset J → Prop) [DecidablePred q] :
      #(univ.filter fun T : {T : Finset J // T.card = s} ↦ q T.1) =
        #(((univ : Finset J).powersetCard s).filter q) := by
    apply card_nbij (fun T ↦ T.1)
    · intro T hT
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, T.2⟩, (mem_filter.mp hT).2⟩
    · exact Subtype.val_injective.injOn
    · intro T hT; obtain ⟨hs, hq⟩ := mem_filter.mp hT
      exact ⟨⟨T, (mem_powersetCard.mp hs).2⟩, by simpa using hq, rfl⟩
  have inter (t : Finset (I × I)) :
      #(t.inf S) = (Fintype.card J - (t.biUnion (support C)).card).choose s := by
    have e : t.inf S = univ.filter fun T ↦ Disjoint T.1 (t.biUnion (support C)) := by
      ext x; simp [mem_inf, S, disjoint_biUnion_right]
    rw [e]
    have hc := count (fun T ↦ Disjoint T (t.biUnion (support C)))
    calc _ = #(((univ : Finset J).powersetCard s).filter fun T ↦
          Disjoint T (t.biUnion (support C))) := by convert hc using 2
      _ = _ := by
        simpa [disjoint_iff_inter_eq_empty, ← card_eq_zero] using
          hypergeom (t.biUnion (support C)) s 0
  have lhs : #(((univ : Finset J).powersetCard s).filter fun T ↦
      Function.Injective (restrict C T)) = #(P.inf fun p ↦ (S p)ᶜ) := by
    have e : P.inf (fun p ↦ (S p)ᶜ) =
        univ.filter fun T : {T : Finset J // T.card = s} ↦ Function.Injective (restrict C T.1) := by
      ext x
      simp only [mem_inf, mem_compl, S, mem_filter, mem_univ, true_and,
        ← (no_violations C _ 1).2, violations, card_eq_zero, filter_eq_empty_iff, Nat.lt_one_iff,
        disjoint_iff_inter_eq_empty, P]
    rw [e]; convert (count _).symm
  rw [lhs, inclusion_exclusion_card_inf_compl, ← sum_fiberwise_of_maps_to (g := Finset.card)
    (t := range (#P + 1)) fun t ht ↦ mem_range.mpr
      (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp ht)))]
  apply sum_congr rfl; intro j _; rw [← powersetCard_eq_filter, mul_sum]
  apply sum_congr rfl; intro U hU
  rw [(mem_powersetCard.mp hU).2, inter]

private lemma common {V : Type*} [Fintype V] (x y : V → A) (t : ℕ)
    (h : hammingDist x y < 2 * t - 1) : ∃ z, hammingDist x z < t ∧ hammingDist y z < t := by
  let : DecidableEq V := Classical.decEq V
  let D := univ.filter fun i ↦ x i ≠ y i; change D.card < 2 * t - 1 at h
  obtain ⟨U, hU, hu⟩ := exists_subset_card_eq (s := D) (min_le_right (t - 1) D.card)
  let z i := if i ∈ U then y i else x i
  have e1 : (univ.filter fun i ↦ x i ≠ z i) = U := by
    ext i; by_cases hi : i ∈ U
    · simp [hi, z, (mem_filter.mp (hU hi)).2]
    · simp [hi, z]
  have e2 : (univ.filter fun i ↦ y i ≠ z i) = D \ U := by
    ext i; by_cases hi : i ∈ U <;> simp [hi, D, z, eq_comm]
  refine ⟨z,?_,?_⟩ <;> unfold hammingDist
  · rw [e1, hu]; omega
  · rw [e2, card_sdiff_of_subset hU, hu]; omega

/-- **Strict decoding is equivalent to no close pair on the retained coordinates.**
For nonempty message type and a fixed mask, a total decoder can correct strictly fewer
than $t$ errors iff the counter at $2t-1$ vanishes (natural subtraction). At $t=0$ this
imposes no correctness requirement. For positive retained length $s$ and integral
$\delta s=t$ this is the book's minimum relative distance $2\delta-1/s$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133
and Proposition 5.5(1), p. 134; the strict-radius criterion is applied here to the actual
punctured message map. -/
theorem decoding [Nonempty I] (C : I → J → A) (T : Finset J) (t : ℕ) :
    (∃ dec : (T → A) → I, ∀ i z, hammingDist (restrict C T i) z < t → dec z = i) ↔
      violations C T (2 * t - 1) = 0 := by
  classical
  rw [(no_violations C T _).1]; constructor
  · rintro ⟨dec, hd⟩ i j hij; by_contra! hlt
    obtain ⟨z, hi, hj⟩ := common _ _ t hlt; exact hij ((hd i z hi).symm.trans (hd j z hj))
  · intro h; let B z i := hammingDist (restrict C T i) z < t
    refine ⟨fun z ↦ if H : ∃ i, B z i then H.choose else Classical.arbitrary I, ?_⟩
    intro i z hi; have H : ∃ i, B z i := ⟨i, hi⟩; simp only [dite_eq_left H]
    by_contra hn; have lower := h _ _ hn; have close := H.choose_spec
    change hammingDist (restrict C T H.choose) z < t at close
    have tri := hammingDist_triangle_right (restrict C T H.choose) (restrict C T i) z; omega

/-- **Relative-radius interpretation on a nonempty mask.**
A strict relative threshold becomes the ceiling of $δ|T|$ in the integer decoding test.
At an integral product this is the original threshold, not one larger.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133; this is the rounding conversion for the punctured length. -/
theorem cutoff (s D : ℕ) (hs : 0 < s) (δ : ℝ) : (D : ℝ) / s < δ ↔ D < ⌈δ * s⌉₊ := by
  rw [Nat.lt_ceil, div_lt_iff₀ (Nat.cast_pos.mpr hs)]

end InformationTheory.Puncture
