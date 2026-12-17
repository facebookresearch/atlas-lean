/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import MathlibExt.NumberTheory.LucasSequence

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Subwords in non-decreasing Dyck paths

The main theorems give both generating functions and the Fibonacci–Lucas closed forms
for three consecutive up steps, valleys, peaks, and the subwords UDU and DDU.

The definitions follow Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in
Non-Decreasing Dyck Paths*, Journal of Integer Sequences 28 (2025), Article
25.1.6. Dyck paths are Mathlib's `DyckWord`s. A Dyck path is non-decreasing when
the heights of its valley vertices (the low points of the factors `DU`), read
from left to right, form a non-decreasing sequence; this is the `0`-Dyck case
of Flórez and Ramírez, *Restricted Dyck paths on valleys sequence*,
arXiv:2108.08299, Section 1. A subword is a contiguous factor, and
`nondecreasingDyckSubwordTotal w n` is the total number of occurrences of `w`
(overlapping occurrences counted separately) summed over the non-decreasing
Dyck paths of semilength `n`. The bivariate generating function
`F_w(x, y) = ∑_{n ≥ 1} ∑_{P} x^n y^{#w(P)}` is a power series in `x` with
coefficients in `ℤ[y]`, and the univariate `D_w(x) = ∑ d_w(n) x^n`. Generating
function identities are stated with the denominator cleared, and the closed
forms with the rational factor cleared, over `ℤ`.

Theorem 11 (p. 12) gives the formulas for UUD. The first-return decomposition
marks the end of an ascent; equality of the total UUD and UDU series then
gives the closed form from Theorem 5 (p. 8).
-/

namespace MetaMathlibExt

@[expose] public section

open DyckStep

/-- **Valley heights.** For a finite sequence $l$ of up steps $U$ and down steps $D$, the valley
heights of $l$ form the list with one entry for each factor $DU$ of $l$, from left to right:
the number of $U$ steps minus the number of $D$ steps in $l$ up to and including the $D$ of
that factor, taken to be $0$ when negative.

Source: Flórez and Ramírez, *Restricted Dyck paths on valleys sequence*,
arXiv:2108.08299, Section 1, the definition of non-decreasing Dyck paths used by
Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing Dyck
Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6. -/
public def dyckValleyHeights (l : List DyckStep) : List ℕ :=
  ((List.range l.length).filter fun i => decide (l[i]? = some D ∧ l[i + 1]? = some U)).map
    fun i => (l.take (i + 1)).count U - (l.take (i + 1)).count D

/-- **Valley heights of UUDUDDUD.** The Dyck path $UUDUDDUD$ has exactly two valleys, of heights
$1$ and $0$ from left to right.

In particular this path is not non-decreasing.

Source: Flórez and Ramírez, *Restricted Dyck paths on valleys sequence*,
arXiv:2108.08299, Section 1. -/
public theorem dyckValleyHeights_UUDUDDUD :
    dyckValleyHeights [U, U, D, U, D, D, U, D] = [1, 0] := by decide

/-- **Valley heights of UDUUDUDD.** The Dyck path $UDUUDUDD$ has exactly two valleys, of heights
$0$ and $1$ from left to right.

Source: Flórez and Ramírez, *Restricted Dyck paths on valleys sequence*,
arXiv:2108.08299, Section 1. -/
public theorem dyckValleyHeights_UDUUDUDD :
    dyckValleyHeights [U, D, U, U, D, U, D, D] = [0, 1] := by decide

/-- **Non-decreasing Dyck paths.** A Dyck path is non-decreasing when its valley heights (the
heights reached after the $D$ of each factor $DU$), read from left to right, form a
non-decreasing sequence.

Source: Flórez and Ramírez, *Restricted Dyck paths on valleys sequence*,
arXiv:2108.08299, Section 1 (the `0`-Dyck paths), as used by Flórez, Junes,
Montoya, and Ramírez, *Counting Subwords in Non-Decreasing Dyck Paths*, Journal of
Integer Sequences 28 (2025), Article 25.1.6. -/
public def IsNondecreasingDyckPath (p : DyckWord) : Prop :=
  (dyckValleyHeights p.toList).Pairwise (· ≤ ·)

/-- Non-decreasing is decidable.

Source: Flórez and Ramírez, *Restricted Dyck paths on valleys sequence*,
arXiv:2108.08299, Section 1. -/
public instance : DecidablePred IsNondecreasingDyckPath := fun p => by
  unfold IsNondecreasingDyckPath
  infer_instance

/-- **Non-decreasing Dyck paths of semilength $n$.** For a natural number $n$, $D_n$ is the finite
set of Dyck paths of semilength $n$ that are non-decreasing: the heights of their valleys (the
height reached after the $D$ of each factor $DU$), read from left to right, form a non-decreasing
sequence.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public def nondecreasingDyckWords (n : ℕ) : Finset {p : DyckWord // p.semilength = n} :=
  Finset.univ.filter fun p => IsNondecreasingDyckPath p.1

/-- **Five non-decreasing Dyck paths of semilength 3.** There are exactly $5$ non-decreasing
Dyck paths of semilength $3$.

These are all five Dyck paths of semilength $3$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public theorem card_nondecreasingDyckWords_three : (nondecreasingDyckWords 3).card = 5 := by
  decide +kernel

/-- **Thirteen non-decreasing Dyck paths of semilength 4.** There are exactly $13$
non-decreasing Dyck paths of semilength $4$.

They are all $14$ Dyck paths of semilength $4$ except $UUDUDDUD$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public theorem card_nondecreasingDyckWords_four : (nondecreasingDyckWords 4).card = 13 := by
  decide +kernel

/-- **Number of occurrences of a subword.** For finite words $w$ and $l$ in the up step $U$ and
the down step $D$, the number of occurrences of $w$ in $l$ is the number of suffixes of $l$,
including $l$ itself and the empty suffix, that begin with $w$. Thus every occurrence of $w$ as a
contiguous subword of $l$ is counted, overlapping occurrences separately.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public def dyckSubwordCount (w l : List DyckStep) : ℕ :=
  l.tails.countP fun t => w.isPrefixOf t

/-- **Occurrences of UU in UUUDDD.** The contiguous subword $UU$ occurs exactly $2$ times in
$UUUDDD$; the two occurrences overlap.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public theorem dyckSubwordCount_UU_UUUDDD :
    dyckSubwordCount [U, U] [U, U, U, D, D, D] = 2 := by decide

/-- **Occurrences of UDU in UDUDUD.** The contiguous subword $UDU$ occurs exactly $2$ times in
$UDUDUD$; the two occurrences overlap.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public theorem dyckSubwordCount_UDU_UDUDUD :
    dyckSubwordCount [U, D, U] [U, D, U, D, U, D] = 2 := by decide

/-- **Total occurrences of a subword in non-decreasing Dyck paths.** For a word $w$ in the steps
$U$ and $D$ and for $n \ge 0$, $d_w(n)$ is the total number of occurrences of $w$ as a contiguous
subword (overlapping occurrences counted separately), summed over all non-decreasing Dyck paths
of semilength $n$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public def nondecreasingDyckSubwordTotal (w : List DyckStep) (n : ℕ) : ℕ :=
  ∑ p ∈ nondecreasingDyckWords n, dyckSubwordCount w p.1.toList

/-- **Peaks in the non-decreasing Dyck paths of semilength three.** Let $d_w(n)$ be the total
number of occurrences of the subword $w$ over all non-decreasing Dyck paths of semilength $n$.
Then $d_{UD}(3) = 10$; that is, the non-decreasing Dyck paths of semilength $3$ have $10$ peaks
$UD$ in total.

All five Dyck paths of semilength $3$ are non-decreasing.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public theorem nondecreasingDyckSubwordTotal_UD_three :
    nondecreasingDyckSubwordTotal [U, D] 3 = 10 := by
  decide +kernel

/-- **Bivariate generating function of a subword in non-decreasing Dyck paths.** For a word $w$
in the steps $U$ and $D$, let $D_n$ be the set of non-decreasing Dyck paths of semilength $n$,
and let $\#w(P)$ be the number of occurrences of $w$ as a contiguous subword of a path $P$,
overlapping occurrences counted separately. The bivariate generating function $F_w(x, y)$ is
the power series in $x$ with coefficients in $\mathbb{Z}[y]$ given by
$$F_w(x, y) = \sum_{n \ge 1} \sum_{P \in D_n} y^{\#w(P)} x^n,$$
so its constant coefficient is $0$: the empty path is not counted.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public noncomputable def nondecreasingDyckSubwordBivariateGF (w : List DyckStep) :
    PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else ∑ p ∈ nondecreasingDyckWords n, Polynomial.X ^ dyckSubwordCount w p.1.toList

/-- **Generating function of the total subword count in non-decreasing Dyck paths.** For a word
$w$ in the steps $U$ and $D$, let $d_w(n)$ be the total number of occurrences of $w$ as a
contiguous subword (overlapping occurrences counted separately) over all non-decreasing Dyck
paths of semilength $n$. The univariate generating function of $w$ is the integer power series
$$D_w(x) = \sum_{n \ge 0} d_w(n) x^n.$$

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Section 1. -/
public noncomputable def nondecreasingDyckSubwordTotalGF (w : List DyckStep) :
    PowerSeries ℤ :=
  PowerSeries.mk fun n => (nondecreasingDyckSubwordTotal w n : ℤ)

/-- **Height of the last peak.** For a finite sequence $l$ of up steps $U$ and down steps $D$,
the last peak height of $l$ is undefined when $l$ has no factor $UD$. Otherwise it is the
height of the peak of the rightmost factor $UD$: the number of $U$ steps minus the number of
$D$ steps in $l$ up to and including the $U$ of that factor, taken to be $0$ when negative.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 16. -/
public def dyckLastPeakHeight (l : List DyckStep) : Option ℕ :=
  ((List.range l.length).filter fun i =>
      decide (l[i]? = some U ∧ l[i + 1]? = some D)).getLast?.map
    fun i => (l.take (i + 1)).count U - (l.take (i + 1)).count D

/-- **Last peak height of UDUUDD.** The last peak of the Dyck path $UDUUDD$ has height $2$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 16. -/
public theorem dyckLastPeakHeight_UDUUDD :
    dyckLastPeakHeight [U, D, U, U, D, D] = some 2 := by decide

/-- **Non-decreasing Dyck paths by height of the last peak.** For natural numbers $n$ and $k$,
$l_{n,k}$ is the number of non-decreasing Dyck paths of semilength $n$ whose last peak (the last
factor $UD$) has height $k$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 16. -/
public def nondecreasingDyckLastPeakCount (n k : ℕ) : ℕ :=
  ((nondecreasingDyckWords n).filter fun p => dyckLastPeakHeight p.1.toList = some k).card

/-- **Non-decreasing Dyck paths of semilength four with last peak at height one.** Exactly four
non-decreasing Dyck paths of semilength $4$ have their last peak at height $1$; that is,
$l_{4,1} = 4$, where $l_{n,k}$ is the number of non-decreasing Dyck paths of semilength $n$
whose last peak has height $k$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 16. -/
public theorem nondecreasingDyckLastPeakCount_four_one :
    nondecreasingDyckLastPeakCount 4 1 = 4 := by
  decide +kernel

/-- The variable `x` of the bivariate generating functions. -/
local notation "𝒙" => (PowerSeries.X : PowerSeries (Polynomial ℤ))
/-- The variable `y` of the bivariate generating functions, a constant in `ℤ[y]`. -/
local notation "𝒚" => PowerSeries.C (Polynomial.X : Polynomial ℤ)
/-- The variable `x` of the univariate generating functions. -/
local notation "𝒛" => (PowerSeries.X : PowerSeries ℤ)

namespace nondecreasingDyck_subword_UUU

private def balance (l : List DyckStep) : ℤ := (l.count U : ℤ) - l.count D

private def valleys (h : ℤ) (l : List DyckStep) : List ℤ :=
  ((List.range l.length).filter fun i => decide (l[i]? = some D ∧ l[i + 1]? = some U)).map
    fun i => h + balance (l.take (i + 1))

private lemma valleys_cons (s : DyckStep) (l : List DyckStep) (h : ℤ) :
    valleys h (s :: l) =
      (if s = D ∧ l[0]? = some U then [h - 1] else []) ++
        valleys (h + (if s = U then 1 else -1)) l := by
  cases s <;> by_cases hh : l[0]? = some U <;>
    simp [valleys, List.range_succ_eq_map, List.filter_map, List.map_map, Function.comp_def,
      balance, hh, Int.sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

private lemma valleys_append_down (l q : List DyckStep) (h : ℤ) :
    valleys h (l ++ D :: q) = valleys h l ++ valleys (h + balance l) (D :: q) := by
  induction l generalizing h with
  | nil => simp [balance, valleys]
  | cons s l ih =>
    simp only [List.cons_append, valleys_cons, ih, List.append_assoc]
    have head : (l ++ D :: q)[0]? = some U ↔ l[0]? = some U := by cases l <;> simp
    simp only [head]
    cases s <;> simp [balance] <;> ring_nf

private lemma valleys_nat (p : DyckWord) :
    valleys 0 p.toList = (dyckValleyHeights p.toList).map (Nat.cast : ℕ → ℤ) := by
  simp only [valleys, dyckValleyHeights, List.map_map, Function.comp_def, zero_add]
  apply List.map_congr_left
  intro i _
  simp [balance, Nat.cast_sub (p.count_D_le_count_U _)]

private lemma valleys_shift (p : DyckWord) :
    valleys 1 p.toList = (valleys 0 p.toList).map (1 + ·) := by
  simp [valleys, List.map_map, Function.comp_def]

private lemma valleys_nonneg (p : DyckWord) {x : ℤ} (h : x ∈ valleys 0 p.toList) : 0 ≤ x := by
  rw [valleys_nat, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  positivity

private lemma valleys_node (p q : DyckWord) :
    valleys 0 (p.nest + q).toList =
      (valleys 0 p.toList).map (1 + ·) ++
        (if q = 0 then [] else [0]) ++ valleys 0 q.toList := by
  change valleys 0 ((U :: p.toList ++ [D]) ++ q.toList) = _
  simp only [List.cons_append, List.append_assoc]
  simp only [valleys_cons, reduceCtorEq, false_and, ite_false,
    List.nil_append, ite_true, zero_add, valleys_append_down, valleys_shift]
  have hb : balance p.toList = 0 := by simp [balance, p.count_U_eq_count_D]
  rw [hb, add_zero]
  by_cases hq : q = 0
  · subst q
    rfl
  · have hh : q.toList[0]? = some U := by
      have hn := DyckWord.toList_ne_nil.mpr hq
      rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr hn), ← List.head_eq_getElem hn,
        q.head_eq_U hn]
    simp [hh, hq]

private lemma nondecreasing_iff (p : DyckWord) :
    IsNondecreasingDyckPath p ↔ (valleys 0 p.toList).Pairwise (· ≤ ·) := by
  simp [IsNondecreasingDyckPath, valleys_nat, List.pairwise_map]

-- A nonempty right part creates a valley at zero after all the valleys of the nested part.
private lemma good_node (p q : DyckWord) :
    IsNondecreasingDyckPath (p.nest + q) ↔
      if q = 0 then IsNondecreasingDyckPath p
      else valleys 0 p.toList = [] ∧ IsNondecreasingDyckPath q := by
  simp only [nondecreasing_iff, valleys_node]
  split_ifs with h
  · subst q
    simp [show valleys 0 (0 : DyckWord).toList = [] from rfl, List.pairwise_map]
  · simp only [List.append_assoc, List.singleton_append, List.pairwise_append,
      List.pairwise_cons, List.mem_cons, List.mem_map, List.pairwise_map]
    constructor
    · rintro ⟨_, ⟨_, hq⟩, cross⟩
      refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_, hq⟩
      intro x hx
      have := cross (1 + x) ⟨x, hx, rfl⟩ 0 (Or.inl rfl)
      have := valleys_nonneg p hx
      omega
    · rintro ⟨hp, hq⟩
      simpa [hp, hq] using fun x hx => @valleys_nonneg q x hx

private lemma flat_node (p q : DyckWord) :
    valleys 0 (p.nest + q).toList = [] ↔ valleys 0 p.toList = [] ∧ q = 0 := by
  rw [valleys_node]
  by_cases h : q = 0 <;> simp [h, show valleys 0 (0 : DyckWord).toList = [] from rfl]

private abbrev occurrences := dyckSubwordCount [U, U, U]

private lemma occurrences_cons (s : DyckStep) (l : List DyckStep) :
    occurrences (s :: l) = occurrences l +
      (if s = U ∧ l[0]? = some U ∧ l[1]? = some U then 1 else 0) := by
  unfold occurrences dyckSubwordCount
  rw [List.tails_cons, List.countP_cons]
  congr 1
  cases s <;> cases l with
  | nil => rfl
  | cons a l =>
    cases a <;> cases l with
    | nil => rfl
    | cons b l => cases b <;> rfl

private lemma occurrences_append_down (l q : List DyckStep) :
    occurrences (l ++ D :: q) = occurrences l + occurrences q := by
  induction l with
  | nil => simp [occurrences_cons, show occurrences [] = 0 from rfl]
  | cons s l ih =>
    have head : (l ++ D :: q)[0]? = some U ∧ (l ++ D :: q)[1]? = some U ↔
        l[0]? = some U ∧ l[1]? = some U := by
      cases l with
      | nil => simp
      | cons a l => cases l <;> simp
    simp only [List.cons_append, occurrences_cons, head, ih]
    omega

private def countFrom (t : ℕ) (p : DyckWord) : ℕ :=
  occurrences (List.replicate t U ++ p.toList)

private lemma countFrom_node (t : ℕ) (p q : DyckWord) :
    countFrom t (p.nest + q) = countFrom (t + 1) p + countFrom 0 q := by
  unfold countFrom
  change occurrences (List.replicate t U ++ ((U :: p.toList ++ [D]) ++ q.toList)) = _
  simp only [List.cons_append, List.append_assoc, List.replicate_zero,
    List.nil_append, List.replicate_succ']
  simpa only [List.append_assoc, List.cons_append] using
    occurrences_append_down (List.replicate t U ++ U :: p.toList) q.toList

private lemma countFrom_three (p : DyckWord) : countFrom 3 p = countFrom 2 p + 1 := by
  change occurrences (U :: U :: U :: p.toList) = occurrences (U :: U :: p.toList) + 1
  rw [occurrences_cons]
  rfl

open BinaryTree Finset PowerSeries

-- Enumerating by binary trees turns the first-return decomposition into a Cauchy product.
private noncomputable def enumerator (w : DyckWord → Polynomial ℤ) :
    PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n => ∑ t ∈ treesOfNumNodesEq n, w (DyckWord.ofTree t)

private lemma enum_paths (w : DyckWord → Polynomial ℤ) (n : ℕ) :
    coeff n (enumerator w) = ∑ p : {p : DyckWord // p.semilength = n}, w p.val := by
  rw [enumerator, coeff_mk, ← Finset.sum_attach]
  symm
  apply Fintype.sum_equiv (DyckWord.equivTreesOfNumNodesEq n)
  intro p
  simp [DyckWord.equivTreesOfNumNodesEq, DyckWord.ofTree_toTree]

private lemma coeff_enum_succ (w : DyckWord → Polynomial ℤ) (n : ℕ) :
    coeff (n + 1) (enumerator w) = ∑ ij ∈ antidiagonal n,
      ∑ p ∈ treesOfNumNodesEq ij.1, ∑ q ∈ treesOfNumNodesEq ij.2,
        w ((DyckWord.ofTree p).nest + DyckWord.ofTree q) := by
  rw [enumerator, coeff_mk, treesOfNumNodesEq_succ, sum_biUnion]
  · apply sum_congr rfl
    intro ij _
    simp only [pairwiseNode, sum_map, sum_product]
    rfl
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
    aesop

private lemma enum_node (w a b c d : DyckWord → Polynomial ℤ)
    (h : ∀ p q, w (p.nest + q) = a p * b q + c p * d q) :
    enumerator w = C (w 0) + X * (enumerator a * enumerator b + enumerator c * enumerator d) := by
  ext1 n
  cases n with
  | zero => simp [enumerator, DyckWord.ofTree]
  | succ n =>
    rw [coeff_enum_succ, map_add, coeff_succ_C, zero_add, coeff_succ_X_mul, map_add,
      coeff_mul, coeff_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro ij _
    simp only [h, enumerator, coeff_mk, sum_add_distrib, sum_mul, mul_sum]
    congr 1 <;> apply sum_comm

private noncomputable def emptyWeight (p : DyckWord) : Polynomial ℤ := if p = 0 then 1 else 0

private lemma enum_empty : enumerator emptyWeight = 1 := by
  ext1 n
  cases n with
  | zero =>
    rw [enumerator, coeff_mk, treesOfNumNodesEq_zero, sum_singleton, coeff_zero_one]
    rfl
  | succ n =>
    rw [coeff_enum_succ, coeff_one, ite_eq_right (Nat.succ_ne_zero _)]
    simp [emptyWeight, DyckWord.nest_ne_zero]

private lemma enum_zero : enumerator 0 = 0 := by ext1; simp [enumerator]

local notation "F" => nondecreasingDyckSubwordBivariateGF [U, U, U]

-- The prefix of t up steps records occurrences that cross into the current path.
private noncomputable def goodWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ countFrom t p else 0

private noncomputable def flatWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if valleys 0 p.toList = [] then Polynomial.X ^ countFrom t p else 0

private noncomputable def rightWeight (w : List DyckStep) (p : DyckWord) : Polynomial ℤ :=
  if p = 0 then 0 else
    if IsNondecreasingDyckPath p then Polynomial.X ^ dyckSubwordCount w p.toList else 0

private lemma good_node_weight (t : ℕ) (p q : DyckWord) :
    goodWeight t (p.nest + q) =
      goodWeight (t + 1) p * emptyWeight q + flatWeight (t + 1) p * rightWeight [U, U, U] q := by
  simp only [goodWeight, good_node, countFrom_node, pow_add, emptyWeight, flatWeight, rightWeight,
    show ∀ q, dyckSubwordCount [U, U, U] q.toList = countFrom 0 q from fun _ => rfl]
  by_cases h : q = 0
  · subst q
    simp [show countFrom 0 0 = 0 from rfl]
  · simp only [h, ite_false, mul_zero, zero_add]
    split_ifs <;> simp_all

private lemma flat_node_weight (t : ℕ) (p q : DyckWord) :
    flatWeight t (p.nest + q) = flatWeight (t + 1) p * emptyWeight q +
      (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
  simp only [flatWeight, flat_node, countFrom_node, emptyWeight, Pi.zero_apply, mul_zero, add_zero]
  by_cases h : q = 0
  · subst q
    simp [show countFrom 0 0 = 0 from rfl]
  · simp [h]

private lemma enum_right (w : List DyckStep) :
    enumerator (rightWeight w) = nondecreasingDyckSubwordBivariateGF w := by
  ext1 n
  cases n with
  | zero => simp [enumerator, rightWeight, nondecreasingDyckSubwordBivariateGF, DyckWord.ofTree]
  | succ n =>
    rw [enum_paths, nondecreasingDyckSubwordBivariateGF, coeff_mk,
      ite_eq_right (Nat.succ_ne_zero _), nondecreasingDyckWords, sum_filter]
    apply sum_congr rfl
    intro p _
    have h : p.val ≠ 0 := fun hp => by simpa [hp] using p.property
    simp [rightWeight, h]

private lemma enum_good_zero (w : List DyckStep) (hw : dyckSubwordCount w [] = 0) :
    enumerator (fun p => if IsNondecreasingDyckPath p then
      Polynomial.X ^ dyckSubwordCount w p.toList else 0) =
        1 + nondecreasingDyckSubwordBivariateGF w := by
  change dyckSubwordCount w (0 : DyckWord).toList = 0 at hw
  rw [← enum_right, ← enum_empty]
  ext1 n
  simp only [map_add, enumerator, coeff_mk, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : DyckWord.ofTree p = 0
  · simp [h, rightWeight, emptyWeight, show IsNondecreasingDyckPath 0 from by decide, hw]
  · simp [h, rightWeight, emptyWeight]

private lemma enum_good_rec (t : ℕ) (ht : t ≤ 2) :
    enumerator (goodWeight t) = 1 + 𝒙 *
      (enumerator (goodWeight (t + 1)) + enumerator (flatWeight (t + 1)) * F) := by
  rw [enum_node _ _ _ _ _ (good_node_weight t), enum_empty, enum_right, mul_one]
  have h : countFrom t 0 = 0 := by interval_cases t <;> rfl
  simp [goodWeight, show IsNondecreasingDyckPath 0 from by decide, h]

private lemma enum_flat_rec (t : ℕ) (ht : t ≤ 2) :
    enumerator (flatWeight t) = 1 + 𝒙 * enumerator (flatWeight (t + 1)) := by
  rw [enum_node _ _ _ _ _ (flat_node_weight t), enum_empty, enum_zero]
  have h : countFrom t 0 = 0 := by interval_cases t <;> rfl
  simp [flatWeight, show valleys 0 (0 : DyckWord).toList = [] from rfl, h]

private lemma enum_mark (a b : DyckWord → Polynomial ℤ)
    (h : ∀ p, a p = Polynomial.X * b p) : enumerator a = 𝒚 * enumerator b := by
  ext1 n
  simp [enumerator, h, mul_sum, coeff_C_mul]

private lemma enum_good_three : enumerator (goodWeight 3) = 𝒚 * enumerator (goodWeight 2) := by
  apply enum_mark
  intro p
  simp [goodWeight, countFrom_three, pow_succ, mul_ite, mul_comm]

private lemma enum_flat_three : enumerator (flatWeight 3) = 𝒚 * enumerator (flatWeight 2) := by
  apply enum_mark
  intro p
  simp [flatWeight, countFrom_three, pow_succ, mul_ite, mul_comm]

private lemma bivariate : (1 - 𝒙 * (2 + 𝒚) + 𝒙 ^ 2 * 𝒚) * F = (1 - 𝒙 * 𝒚) * 𝒙 := by
  have g₀ := enum_good_rec 0 (by decide)
  have g₁ := enum_good_rec 1 (by decide)
  have g₂ := enum_good_rec 2 (by decide)
  have p₁ := enum_flat_rec 1 (by decide)
  have p₂ := enum_flat_rec 2 (by decide)
  rw [show enumerator (goodWeight 0) = 1 + F from enum_good_zero [U, U, U] rfl] at g₀
  rw [enum_good_three, enum_flat_three] at g₂
  rw [enum_flat_three] at p₂
  -- Eliminate the series with one or two prefixed up steps.
  let a := 1 - 𝒙 * 𝒚
  have h₁ : a * enumerator (goodWeight 1) =
      a + 𝒙 + 𝒙 * enumerator (flatWeight 2) * F := by
    dsimp [a]
    linear_combination (1 - 𝒙 * 𝒚) * g₁ + 𝒙 * g₂
  have h₂ : a * (1 - 𝒙) * F = 𝒙 * (a + 𝒙) +
      (1 + a) * 𝒙 ^ 2 * enumerator (flatWeight 2) * F := by
    linear_combination a * g₀ + a * 𝒙 * F * p₁ + 𝒙 * h₁
  have hn : a + 𝒙 ≠ 0 := by
    intro e
    have := congrArg PowerSeries.constantCoeff e
    simp [a] at this
  apply mul_left_cancel₀ hn
  dsimp [a] at h₂ ⊢
  linear_combination (1 - 𝒙 * 𝒚) * h₂ + (2 - 𝒙 * 𝒚) * 𝒙 ^ 2 * F * p₂

local notation "T" => nondecreasingDyckSubwordTotalGF [U, U, U]

private noncomputable abbrev value := PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))

-- Differentiate the marking polynomial at one to count all marked positions.
private noncomputable def slope (s : PowerSeries (Polynomial ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((coeff n s).derivative).eval 1

private lemma coeff_slope (s : PowerSeries (Polynomial ℤ)) (n : ℕ) :
    coeff n (slope s) = (coeff n s).derivative.eval 1 := coeff_mk n _

private lemma slope_add (u v : PowerSeries (Polynomial ℤ)) :
    slope (u + v) = slope u + slope v := by ext1; simp [slope]

private lemma slope_sub (u v : PowerSeries (Polynomial ℤ)) :
    slope (u - v) = slope u - slope v := by ext1; simp [slope]

private lemma slope_X (u : PowerSeries (Polynomial ℤ)) :
    slope (𝒙 * u) = 𝒛 * slope u := by
  ext1 n
  cases n <;> simp [slope, coeff_succ_X_mul]

private lemma slope_Y (u : PowerSeries (Polynomial ℤ)) :
    slope (𝒚 * u) = value u + slope u := by
  ext1 n
  simp [slope, value, Polynomial.derivative_mul, coeff_C_mul, coeff_map]

private lemma slope_one : slope 1 = 0 := by
  ext1 n
  by_cases h : n = 0 <;> simp [slope, coeff_one, h]

private lemma slope_F (w : List DyckStep) (h : nondecreasingDyckSubwordTotal w 0 = 0) :
    slope (nondecreasingDyckSubwordBivariateGF w) = nondecreasingDyckSubwordTotalGF w := by
  ext1 n
  cases n with
  | zero =>
    simp [slope, nondecreasingDyckSubwordBivariateGF, nondecreasingDyckSubwordTotalGF,
      h]
  | succ n =>
    simp [slope, nondecreasingDyckSubwordBivariateGF, nondecreasingDyckSubwordTotalGF,
      nondecreasingDyckSubwordTotal, Polynomial.eval_finsetSum,
      Polynomial.derivative_X_pow]

private lemma totalGF : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * T = 𝒛 ^ 3 := by
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * (𝒚 * 1)) +
      𝒙 * (F + F + 𝒚 * F) - 𝒙 * (𝒙 * (𝒚 * F)) := by
    linear_combination bivariate
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [U, U, U] (by decide +kernel), map_one] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + (𝒛 - 𝒛 ^ 2) * e

-- A common squared denominator gives a fourth-order recurrence for both subwords.
private abbrev total (w : List DyckStep) (n : ℕ) : ℤ := nondecreasingDyckSubwordTotal w n

private def closedForm (a b c d : ℤ) (n : ℕ) : ℤ :=
  (a * n + b) * (Nat.fib (2 * n) : ℤ) + (c * n + d) * (lucasNumber (2 * n) : ℤ)

private lemma total_rec (w : List DyckStep) (rhs : PowerSeries ℤ)
    (hg : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * nondecreasingDyckSubwordTotalGF w = rhs)
    (n : ℕ) (hn : coeff (n + 4) rhs = 0) : total w (n + 4) =
      6 * total w (n + 3) - 11 * total w (n + 2) + 6 * total w (n + 1) - total w n := by
  let t := nondecreasingDyckSubwordTotalGF w
  have h : t - 𝒛 * (6 * t) + 𝒛 * (𝒛 * (11 * t)) -
      𝒛 * (𝒛 * (𝒛 * (6 * t))) + 𝒛 * (𝒛 * (𝒛 * (𝒛 * t))) = rhs := by
    dsimp only [t]
    linear_combination hg
  have e := congrArg (coeff (n + 4)) h
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_ofNat_mul, hn, t,
    nondecreasingDyckSubwordTotalGF, coeff_mk] at e
  linear_combination e

private lemma closedForm_rec (a b c d : ℤ) (n : ℕ) : closedForm a b c d (n + 4) =
    6 * closedForm a b c d (n + 3) - 11 * closedForm a b c d (n + 2) +
      6 * closedForm a b c d (n + 1) - closedForm a b c d n := by
  have hf (k : ℕ) : (Nat.fib (k + 2) : ℤ) = Nat.fib k + (Nat.fib (k + 1) : ℤ) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  have hl (k : ℕ) : (lucasNumber (k + 2) : ℤ) = lucasNumber (k + 1) + (lucasNumber k : ℤ) := by
    rw [lucasNumber, Nat.cast_add]
  simp only [closedForm, Nat.mul_add, Nat.reduceMul, Nat.cast_add, Nat.cast_ofNat]
  generalize 2 * n = k
  rw [hf (k + 6), hl (k + 6), hf (k + 5), hl (k + 5), hf (k + 4), hl (k + 4),
    hf (k + 3), hl (k + 3), hf (k + 2), hl (k + 2), hf (k + 1), hl (k + 1), hf k, hl k]
  ring

private lemma closed (w : List DyckStep) (a b c d : ℤ) (rhs : PowerSeries ℤ)
    (hg : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * nondecreasingDyckSubwordTotalGF w = rhs)
    (hn : ∀ n, coeff (n + 4) rhs = 0)
    (hbase : ∀ n < 4, 10 * total w n = closedForm a b c d n) (n : ℕ) :
    10 * total w n = closedForm a b c d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => exact hbase _ (by decide)
    | k + 4 =>
      rw [total_rec w rhs hg k (hn k), closedForm_rec]
      linear_combination 6 * ih (k + 3) (by omega) - 11 * ih (k + 2) (by omega) +
        6 * ih (k + 1) (by omega) - ih k (by omega)

end nondecreasingDyck_subword_UUU

/-- **Subword $UUU$ in non-decreasing Dyck paths.** Let $F_{UUU}(x, y) \in \mathbb{Z}[y][[x]]$ be
the bivariate generating function with constant term $0$ in which, for $n \ge 1$, the coefficient
of $x^n$ is the sum of $y^{k(P)}$ over the non-decreasing Dyck paths $P$ of semilength $n$, where
$k(P)$ is the number of occurrences of the subword $UUU$ in $P$ (overlapping occurrences counted
separately). Let $d_{UUU}(n)$ be the total number of occurrences of $UUU$ over all non-decreasing
Dyck paths of semilength $n$, let $D_{UUU}(x) = \sum_{n \ge 0} d_{UUU}(n) x^n \in \mathbb{Z}[[x]]$,
and let $F_n$ and $L_n$ denote the Fibonacci and Lucas numbers. Then
$(1 - x(2 + y) + x^2 y) F_{UUU}(x, y) = (1 - xy) x$, $(1 - 3x + x^2)^2 D_{UUU}(x) = x^3$, and
for every $n \ge 1$, $10\, d_{UUU}(n) = -(5n + 4) F_{2n} + 3n L_{2n}$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 4
(`jis-2025-25.1.6-thm-4`). -/
public theorem nondecreasingDyck_subword_UUU :
    (1 - 𝒙 * (2 + 𝒚) + 𝒙 ^ 2 * 𝒚) * nondecreasingDyckSubwordBivariateGF [U, U, U]
        = (1 - 𝒙 * 𝒚) * 𝒙 ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [U, U, U] = 𝒛 ^ 3 ∧
    ∀ n : ℕ, 1 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [U, U, U] n : ℤ) =
        -(5 * (n : ℤ) + 4) * (Nat.fib (2 * n) : ℤ) + 3 * (n : ℤ) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_UUU.bivariate, nondecreasingDyck_subword_UUU.totalGF, fun n _ => by
    have h := nondecreasingDyck_subword_UUU.closed [U, U, U] (-5) (-4) 3 0 _
      nondecreasingDyck_subword_UUU.totalGF
      (fun k => by simp [PowerSeries.coeff_X_pow, show k + 4 ≠ 3 by omega])
      (fun k hk => by interval_cases k <;> decide +kernel) n
    unfold nondecreasingDyck_subword_UUU.closedForm at h
    linear_combination h⟩

namespace nondecreasingDyck_subword_DU

open nondecreasingDyck_subword_UUU (valleys valleys_cons valleys_node good_node flat_node
  enumerator enum_node enum_empty enum_zero enum_right enum_good_zero enum_mark emptyWeight
  rightWeight value slope slope_sub slope_add slope_X slope_Y slope_one slope_F)
open PowerSeries

local notation "F" => nondecreasingDyckSubwordBivariateGF [D, U]
local notation "T" => nondecreasingDyckSubwordTotalGF [D, U]

-- Each occurrence of DU contributes one valley, regardless of the starting height.
private lemma count_eq_length (l : List DyckStep) (h : ℤ) :
    dyckSubwordCount [D, U] l = (valleys h l).length := by
  induction l generalizing h with
  | nil => rfl
  | cons s l ih =>
    have step : dyckSubwordCount [D, U] (s :: l) = dyckSubwordCount [D, U] l +
        (if s = D ∧ l[0]? = some U then 1 else 0) := by
      unfold dyckSubwordCount
      rw [List.tails_cons, List.countP_cons]
      congr 1
      cases s <;> cases l with
      | nil => rfl
      | cons a l => cases a <;> rfl
    rw [step, valleys_cons, List.length_append, ← ih]
    split <;> simp [Nat.add_comm]

private lemma count_node (p q : DyckWord) :
    dyckSubwordCount [D, U] (p.nest + q).toList =
      dyckSubwordCount [D, U] p.toList + dyckSubwordCount [D, U] q.toList +
        (if q = 0 then 0 else 1) := by
  simp only [fun l => count_eq_length l 0, valleys_node, List.length_append, List.length_map]
  split <;> simp [Nat.add_right_comm]

private noncomputable def weight (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ dyckSubwordCount [D, U] p.toList else 0

private noncomputable def pyramidWeight (p : DyckWord) : Polynomial ℤ :=
  if valleys 0 p.toList = [] then 1 else 0

-- With a nonempty suffix, the nested path must be a pyramid and the join is a new valley.
private lemma weight_node (p q : DyckWord) :
    weight (p.nest + q) = weight p * emptyWeight q +
      (Polynomial.X * pyramidWeight p) * rightWeight [D, U] q := by
  simp only [weight, count_node, good_node]
  by_cases hq : q = 0
  · subst q
    simp [emptyWeight, rightWeight,
      show dyckSubwordCount [D, U] (0 : DyckWord).toList = 0 from rfl]
  · by_cases hp : valleys 0 p.toList = []
    · have hc : dyckSubwordCount [D, U] p.toList = 0 := by rw [count_eq_length _ 0, hp]; rfl
      simp [rightWeight, emptyWeight, pyramidWeight, hq, hp, hc,
        pow_succ, mul_ite, mul_comm]
    · simp [rightWeight, emptyWeight, pyramidWeight, hq, hp]

private lemma pyramid_series : enumerator pyramidWeight = 1 + 𝒙 * enumerator pyramidWeight := by
  have h (p q : DyckWord) : pyramidWeight (p.nest + q) =
      pyramidWeight p * emptyWeight q +
        (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
    simp only [pyramidWeight, flat_node]
    by_cases hq : q = 0 <;> simp [emptyWeight, hq]
  simpa [enum_empty, enum_zero, show pyramidWeight 0 = 1 from rfl] using enum_node _ _ _ _ _ h

private lemma bivariate : (1 - 2 * 𝒙 + 𝒙 ^ 2 - 𝒙 * 𝒚) * F = (1 - 𝒙) * 𝒙 := by
  have h := enum_node _ _ _ _ _ weight_node
  rw [show enumerator weight = 1 + F from enum_good_zero [D, U] rfl, enum_empty, enum_right,
    enum_mark _ pyramidWeight (fun _ => rfl), show weight 0 = 1 from rfl, map_one, mul_one] at h
  linear_combination (1 - 𝒙) * h + 𝒙 * 𝒚 * F * pyramid_series

private lemma totalGF : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * T = (1 - 𝒛) * 𝒛 ^ 2 := by
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) + 𝒙 * (F + F + 𝒚 * F) - 𝒙 * (𝒙 * F) := by
    linear_combination bivariate
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [D, U] (by decide +kernel)] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + 𝒛 * e

end nondecreasingDyck_subword_DU

/-- **The subword $DU$ in non-decreasing Dyck paths.** Let $F_{DU}(x, y)$ and $D_{DU}(x)$ be the
bivariate and univariate generating functions of the subword $DU$ in non-decreasing Dyck paths,
let $d_{DU}(n)$ be the total number of occurrences of $DU$ over all non-decreasing Dyck paths of
semilength $n$, and let $F_n$ and $L_n$ denote the Fibonacci and Lucas numbers. Then
$$(1 - 2x + x^2 - xy) F_{DU}(x, y) = (1 - x) x$$
in $\mathbb{Z}[y][[x]]$,
$$(1 - 3x + x^2)^2 D_{DU}(x) = (1 - x) x^2$$
in $\mathbb{Z}[[x]]$, and for every $n \ge 1$,
$$10 d_{DU}(n) = (5n - 2) F_{2n} - n L_{2n}.$$

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 2
(`jis-2025-25.1.6-thm-2`). -/
public theorem nondecreasingDyck_subword_DU :
    (1 - 2 * 𝒙 + 𝒙 ^ 2 - 𝒙 * 𝒚) * nondecreasingDyckSubwordBivariateGF [D, U] = (1 - 𝒙) * 𝒙 ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [D, U] = (1 - 𝒛) * 𝒛 ^ 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [D, U] n : ℤ) =
        (5 * (n : ℤ) - 2) * (Nat.fib (2 * n) : ℤ) - (n : ℤ) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_DU.bivariate, nondecreasingDyck_subword_DU.totalGF, fun n _ => by
    have h := nondecreasingDyck_subword_UUU.closed [D, U] 5 (-2) (-1) 0 _
      nondecreasingDyck_subword_DU.totalGF
      (fun k => by
        simp [sub_mul, ← pow_succ', PowerSeries.coeff_X_pow, show k + 4 ≠ 2 by omega,
          show k + 4 ≠ 3 by omega])
      (fun k hk => by interval_cases k <;> decide +kernel) n
    unfold nondecreasingDyck_subword_UUU.closedForm at h
    linear_combination h⟩

namespace nondecreasingDyck_subword_UD

open nondecreasingDyck_subword_UUU (value slope_Y slope_F total closedForm total_rec closedForm_rec)
open PowerSeries

private lemma count_pair_cons (s t a b : DyckStep) (l : List DyckStep) :
    dyckSubwordCount [s, t] (a :: b :: l) =
      dyckSubwordCount [s, t] (b :: l) + (if a = s ∧ b = t then 1 else 0) := by
  unfold dyckSubwordCount
  rw [List.tails_cons, List.countP_cons]
  congr 1
  cases s <;> cases t <;> cases a <;> cases b <;> rfl

-- Each adjacent transition changes the indicator of an up step by its signed contribution.
private lemma transition_balance (l : List DyckStep) :
    dyckSubwordCount [U, D] l + (if l.getLast? = some U then 1 else 0) =
      dyckSubwordCount [D, U] l + (if l.head? = some U then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => cases a <;> decide
    | cons b l =>
      simp only [count_pair_cons, List.getLast?_cons_cons, List.head?_cons]
      simp only [List.head?_cons] at ih
      cases a <;> cases b <;> simp_all
      omega

private lemma count_eq (p : DyckWord) (hp : p ≠ 0) :
    dyckSubwordCount [U, D] p.toList = dyckSubwordCount [D, U] p.toList + 1 := by
  have h := DyckWord.toList_ne_nil.mpr hp
  simpa [List.head?_eq_some_head h, List.getLast?_eq_some_getLast h,
    p.head_eq_U h, p.getLast_eq_D h] using transition_balance p.toList

local notation "FUD" => nondecreasingDyckSubwordBivariateGF [U, D]
local notation "FDU" => nondecreasingDyckSubwordBivariateGF [D, U]
local notation "TUD" => nondecreasingDyckSubwordTotalGF [U, D]
local notation "TDU" => nondecreasingDyckSubwordTotalGF [D, U]

private lemma bivariate_shift : FUD = 𝒚 * FDU := by
  ext1 n
  by_cases hn : n = 0
  · simp [nondecreasingDyckSubwordBivariateGF, coeff_C_mul, hn]
  · simp only [nondecreasingDyckSubwordBivariateGF, coeff_C_mul, coeff_mk, hn, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : p.val ≠ 0 := by
      intro h
      exact hn (by simpa [h] using p.property.symm)
    rw [count_eq _ hp, pow_succ']

private lemma bivariate : (1 - 2 * 𝒙 + 𝒙 ^ 2 - 𝒙 * 𝒚) * FUD = (1 - 𝒙) * 𝒙 * 𝒚 := by
  rw [bivariate_shift, mul_left_comm, nondecreasingDyck_subword_DU.1, mul_comm]

private lemma totalGF : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * TUD = 𝒛 * (1 - 𝒛) ^ 3 := by
  have hvalue : (1 - 3 * 𝒛 + 𝒛 ^ 2) * value FDU = (1 - 𝒛) * 𝒛 := by
    have h := congrArg value nondecreasingDyck_subword_DU.1
    simp [value, PowerSeries.map_X, PowerSeries.map_C, map_ofNat] at h
    linear_combination h
  have htotal : TUD = value FDU + TDU := by
    rw [← slope_F [U, D] (by decide +kernel), bivariate_shift, slope_Y,
      slope_F [D, U] (by decide +kernel)]
  rw [htotal]
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * hvalue + nondecreasingDyck_subword_DU.2.1

private lemma closed (n : ℕ) (hn : 1 ≤ n) : 10 * total [U, D] n = closedForm 5 (-7) (-1) 5 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 | 2 | 3 | 4 => decide +kernel
    | k + 5 =>
      have hpoly : 𝒛 * (1 - 𝒛) ^ 3 = 𝒛 ^ 1 - 3 * 𝒛 ^ 2 + 3 * 𝒛 ^ 3 - 𝒛 ^ 4 := by ring
      have hz : coeff ((k + 1) + 4) (𝒛 * (1 - 𝒛) ^ 3) = 0 := by
        simp only [hpoly, map_sub, map_add, coeff_X_pow, coeff_ofNat_mul]
        split_ifs <;> omega
      rw [total_rec _ _ totalGF (k + 1) hz, closedForm_rec 5 (-7) (-1) 5 (k + 1)]
      linear_combination 6 * ih (k + 1 + 3) (by omega) (by omega) -
        11 * ih (k + 1 + 2) (by omega) (by omega) +
        6 * ih (k + 1 + 1) (by omega) (by omega) - ih (k + 1) (by omega) (by omega)

end nondecreasingDyck_subword_UD

/-- **Generating functions and closed form for the subword $UD$ in non-decreasing Dyck paths.**
For $n \ge 0$ let $\mathcal{D}_n$ be the set of non-decreasing Dyck paths of semilength $n$, let
$\#_{UD}(P)$ be the number of occurrences of the subword $UD$ in a path $P$, and let
$d_{UD}(n) = \sum_{P \in \mathcal{D}_n} \#_{UD}(P)$. Let
$F_{UD}(x, y) = \sum_{n \ge 1} \sum_{P \in \mathcal{D}_n} y^{\#_{UD}(P)} x^n$, a power series in
$x$ with coefficients in $\mathbb{Z}[y]$, and $D_{UD}(x) = \sum_{n \ge 0} d_{UD}(n) x^n$ in
$\mathbb{Z}[[x]]$. Then $(1 - 2x + x^2 - xy) F_{UD}(x, y) = (1 - x) x y$ and
$(1 - 3x + x^2)^2 D_{UD}(x) = x (1 - x)^3$, and for every $n \ge 1$,
$$10\, d_{UD}(n) = (5n - 7) F_{2n} - (n - 5) L_{2n},$$
where $F_k$ and $L_k$ are the Fibonacci and Lucas numbers ($F_0 = 0$, $F_1 = 1$, $L_0 = 2$,
$L_1 = 1$).

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 1
(`jis-2025-25.1.6-thm-1`). -/
public theorem nondecreasingDyck_subword_UD :
    (1 - 2 * 𝒙 + 𝒙 ^ 2 - 𝒙 * 𝒚) * nondecreasingDyckSubwordBivariateGF [U, D] = (1 - 𝒙) * 𝒙 * 𝒚 ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [U, D] = 𝒛 * (1 - 𝒛) ^ 3 ∧
    ∀ n : ℕ, 1 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [U, D] n : ℤ) =
        (5 * (n : ℤ) - 7) * (Nat.fib (2 * n) : ℤ) - ((n : ℤ) - 5) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_UD.bivariate, nondecreasingDyck_subword_UD.totalGF, fun n hn => by
    have h := nondecreasingDyck_subword_UD.closed n hn
    unfold nondecreasingDyck_subword_UUU.closedForm at h
    linear_combination h⟩

namespace nondecreasingDyck_subword_UDU

open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_empty
  enum_zero enum_right enum_good_zero emptyWeight rightWeight value slope slope_sub slope_add
  slope_X slope_Y slope_one slope_F total closedForm total_rec closedForm_rec)
open nondecreasingDyck_subword_DU (pyramidWeight pyramid_series)
open PowerSeries

private abbrev occurrences := dyckSubwordCount [U, D, U]

private lemma occurrences_pair (a b : DyckStep) (l : List DyckStep) :
    occurrences (a :: b :: l) = occurrences (b :: l) +
      (if a = U ∧ b = D ∧ l.head? = some U then 1 else 0) := by
  unfold occurrences dyckSubwordCount
  rw [List.tails_cons, List.countP_cons]
  congr 1
  cases a <;> cases b <;> cases l with
  | nil => rfl
  | cons c l => cases c <;> rfl

private lemma occurrences_down (l : List DyckStep) : occurrences (D :: l) = occurrences l := by
  unfold occurrences dyckSubwordCount
  rw [List.tails_cons, List.countP_cons]
  rfl

-- The separating down step can only be the middle letter of a new occurrence.
private lemma occurrences_join (l q : List DyckStep) :
    occurrences (l ++ D :: q) = occurrences l + occurrences q +
      (if l.getLast? = some U ∧ q.head? = some U then 1 else 0) := by
  induction l with
  | nil => simp [occurrences_down, show occurrences [] = 0 from rfl]
  | cons a l ih =>
    cases l with
    | nil =>
      simp [occurrences_pair, occurrences_down, show occurrences [a] = 0 by cases a <;> rfl]
    | cons b l =>
      have hh : (l ++ D :: q).head? = some U ↔ l.head? = some U := by cases l <;> simp
      simp only [List.cons_append, occurrences_pair, hh, List.getLast?_cons_cons]
      simp only [List.cons_append] at ih
      omega

private lemma count_node (p q : DyckWord) :
    occurrences (p.nest + q).toList = occurrences p.toList + occurrences q.toList +
      (if p = 0 ∧ q ≠ 0 then 1 else 0) := by
  change occurrences ((U :: p.toList ++ [D]) ++ q.toList) = _
  rw [List.append_assoc, List.singleton_append, occurrences_join]
  have hq : q.toList.head? = some U ↔ q ≠ 0 := by
    by_cases h : q = 0
    · subst q; decide
    · have hn := DyckWord.toList_ne_nil.mpr h
      simp [h, List.head?_eq_some_head hn, q.head_eq_U hn]
  simp only [hq]
  by_cases h : p = 0
  · subst p
    simp [show (0 : DyckWord).toList = [] from rfl,
      show occurrences [U] = occurrences [] from rfl]
  · have hn := DyckWord.toList_ne_nil.mpr h
    have hl : (U :: p.toList).getLast? = some D := by
      rw [List.getLast?_cons_of_ne_nil hn, List.getLast?_eq_some_getLast hn, p.getLast_eq_D hn]
    have hc : occurrences (U :: p.toList) = occurrences p.toList := by
      have hh : U :: p.toList.tail = p.toList := by
        simpa [p.head_eq_U hn] using List.cons_head_tail hn
      rw [← hh, occurrences_pair]
      simp
    simp [hl, hc, h]

private lemma occurrences_flat (p : DyckWord) (hp : valleys 0 p.toList = []) :
    occurrences p.toList = 0 := by
  rw [← DyckWord.ofTree_toTree p] at hp ⊢
  generalize p.toTree = t at hp ⊢
  induction t with
  | nil => rfl
  | node _ l r ih _ =>
    obtain ⟨hl, hr⟩ := (flat_node _ _).mp hp
    rw [DyckWord.ofTree, count_node, hr, ih hl]
    simp [show occurrences (0 : DyckWord).toList = 0 from rfl]

private noncomputable def weight (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ occurrences p.toList else 0

-- When the right part is nonempty, the nested part must be a pyramid.
-- Only the empty interior gives the extra UDU at their join.
private noncomputable def joinWeight (p : DyckWord) : Polynomial ℤ :=
  if p = 0 then Polynomial.X else pyramidWeight p

private lemma weight_node (p q : DyckWord) :
    weight (p.nest + q) =
      weight p * emptyWeight q + joinWeight p * rightWeight [U, D, U] q := by
  simp only [weight, count_node, good_node, joinWeight, pyramidWeight, emptyWeight, rightWeight]
  by_cases hq : q = 0
  · subst q
    simp [show occurrences (0 : DyckWord).toList = 0 from rfl]
  · by_cases hp : p = 0
    · subst p
      simp [hq, show valleys 0 (0 : DyckWord).toList = [] from rfl,
        show occurrences (0 : DyckWord).toList = 0 from rfl, pow_succ', mul_ite, occurrences]
    · by_cases hf : valleys 0 p.toList = []
      · simp [hp, hq, hf, occurrences_flat p hf, occurrences]
      · simp [hp, hq, hf]

private lemma join_series : enumerator joinWeight = 𝒚 + 𝒙 * enumerator pyramidWeight := by
  have h (p q : DyckWord) : joinWeight (p.nest + q) = pyramidWeight p * emptyWeight q +
      (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
    simp only [joinWeight, add_eq_zero, DyckWord.nest_ne_zero, false_and, ite_false,
      pyramidWeight, flat_node]
    by_cases hq : q = 0 <;> simp [emptyWeight, hq]
  simpa [enum_empty, enum_zero, show joinWeight 0 = Polynomial.X from rfl]
    using enum_node _ _ _ _ _ h

local notation "F" => nondecreasingDyckSubwordBivariateGF [U, D, U]
local notation "T" => nondecreasingDyckSubwordTotalGF [U, D, U]

private lemma bivariate : (1 - 𝒙 * (2 + 𝒚) + 𝒙 ^ 2 * 𝒚) * F = (1 - 𝒙) * 𝒙 := by
  have h := enum_node _ _ _ _ _ weight_node
  rw [show enumerator weight = 1 + F from enum_good_zero [U, D, U] rfl, enum_empty, enum_right,
    join_series, show weight 0 = 1 from rfl, map_one, mul_one] at h
  linear_combination (1 - 𝒙) * h + 𝒙 ^ 2 * F * pyramid_series

private lemma totalGF : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * T = 𝒛 ^ 2 * (1 - 𝒛) ^ 2 := by
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) +
      𝒙 * (F + F + 𝒚 * F) - 𝒙 * (𝒙 * (𝒚 * F)) := by
    linear_combination bivariate
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [U, D, U] (by decide +kernel)] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + (𝒛 - 𝒛 ^ 2) * e

private lemma closed (n : ℕ) (hn : 1 ≤ n) :
    10 * total [U, D, U] n = closedForm (-5) 11 3 (-5) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 | 2 | 3 | 4 => decide +kernel
    | k + 5 =>
      have hpoly : 𝒛 ^ 2 * (1 - 𝒛) ^ 2 = 𝒛 ^ 2 - 2 * 𝒛 ^ 3 + 𝒛 ^ 4 := by ring
      have hz : coeff ((k + 1) + 4) (𝒛 ^ 2 * (1 - 𝒛) ^ 2) = 0 := by
        simp only [hpoly, map_sub, map_add, coeff_X_pow, coeff_ofNat_mul]
        split_ifs <;> omega
      rw [total_rec _ _ totalGF (k + 1) hz, closedForm_rec (-5) 11 3 (-5) (k + 1)]
      linear_combination 6 * ih (k + 1 + 3) (by omega) (by omega) -
        11 * ih (k + 1 + 2) (by omega) (by omega) +
        6 * ih (k + 1 + 1) (by omega) (by omega) - ih (k + 1) (by omega) (by omega)

end nondecreasingDyck_subword_UDU

/-- **Generating functions and closed form for the subword $UDU$ in non-decreasing Dyck paths.**
For $n \ge 0$ let $\mathcal{D}_n$ be the set of non-decreasing Dyck paths of semilength $n$, let
$\#_{UDU}(P)$ be the number of occurrences of the subword $UDU$ in a path $P$, and let
$d_{UDU}(n) = \sum_{P \in \mathcal{D}_n} \#_{UDU}(P)$. Let
$F_{UDU}(x, y) = \sum_{n \ge 1} \sum_{P \in \mathcal{D}_n} y^{\#_{UDU}(P)} x^n$, a power series
in $x$ with coefficients in $\mathbb{Z}[y]$, and $D_{UDU}(x) = \sum_{n \ge 0} d_{UDU}(n) x^n$ in
$\mathbb{Z}[[x]]$. Then $(1 - x(2 + y) + x^2 y) F_{UDU}(x, y) = (1 - x) x$ and
$(1 - 3x + x^2)^2 D_{UDU}(x) = x^2 (1 - x)^2$, and for every $n \ge 1$,
$$10\, d_{UDU}(n) = (11 - 5n) F_{2n} + (3n - 5) L_{2n},$$
where $F_k$ and $L_k$ are the Fibonacci and Lucas numbers ($F_0 = 0$, $F_1 = 1$, $L_0 = 2$,
$L_1 = 1$).

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 5
(`jis-2025-25.1.6-thm-5`). -/
public theorem nondecreasingDyck_subword_UDU :
    (1 - 𝒙 * (2 + 𝒚) + 𝒙 ^ 2 * 𝒚) * nondecreasingDyckSubwordBivariateGF [U, D, U] = (1 - 𝒙) * 𝒙 ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [U, D, U] = 𝒛 ^ 2 * (1 - 𝒛) ^ 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [U, D, U] n : ℤ) =
        (-5 * (n : ℤ) + 11) * (Nat.fib (2 * n) : ℤ) +
          (3 * (n : ℤ) - 5) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_UDU.bivariate, nondecreasingDyck_subword_UDU.totalGF, fun n hn => by
    have h := nondecreasingDyck_subword_UDU.closed n hn
    unfold nondecreasingDyck_subword_UUU.closedForm at h
    linear_combination h⟩

namespace nondecreasingDyck_subword_U_pow

open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_paths
  enum_empty enum_zero enum_right enum_good_zero emptyWeight rightWeight value slope slope_add
  slope_X slope_F)
open PowerSeries Finset

private abbrev starts (r : ℕ) (l : List DyckStep) : Bool := (List.replicate r U).isPrefixOf l

private abbrev count (r : ℕ) := dyckSubwordCount (List.replicate (r + 1) U)

private lemma starts_append_down (r : ℕ) (l q : List DyckStep) :
    starts r (l ++ D :: q) = starts r l := by
  induction r generalizing l with
  | zero => rfl
  | succ r ih =>
    cases l with
    | nil => rfl
    | cons s l =>
      simp only [starts, List.cons_append, List.replicate_succ, List.isPrefixOf_cons_cons, ih]

private lemma count_zero (r : ℕ) : count r (0 : DyckWord).toList = 0 := rfl

private lemma count_nil (r : ℕ) : count r [] = 0 := rfl

private lemma count_up (r : ℕ) (l : List DyckStep) :
    count r (U :: l) = count r l + (if starts r l then 1 else 0) := by
  simp only [count, dyckSubwordCount, List.tails_cons, List.countP_cons, List.replicate_succ,
    List.isPrefixOf_cons_cons, show (U == U) = true from rfl, Bool.true_and]

private lemma count_down (r : ℕ) (l : List DyckStep) : count r (D :: l) = count r l := rfl

private lemma count_append_down (r : ℕ) (l q : List DyckStep) :
    count r (l ++ D :: q) = count r l + count r q := by
  induction l with
  | nil => simp [count_down, count_nil]
  | cons s l ih =>
    cases s <;> simp [count_up, count_down, starts_append_down, ih, Nat.add_right_comm]

private lemma starts_node (r : ℕ) (p q : DyckWord) :
    starts (r + 1) (p.nest + q).toList = starts r p.toList := by
  change starts (r + 1) ((U :: p.toList ++ [D]) ++ q.toList) = _
  simpa only [starts, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append,
    List.replicate_succ, List.isPrefixOf_cons_cons, show (U == U) = true from rfl,
    Bool.true_and] using starts_append_down r p.toList q.toList

private lemma count_node (r : ℕ) (p q : DyckWord) :
    count r (p.nest + q).toList = count r (U :: p.toList) + count r q.toList := by
  change count r ((U :: p.toList ++ [D]) ++ q.toList) = _
  simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
    count_append_down r (U :: p.toList) q.toList

private abbrev Flat (p : DyckWord) : Prop := valleys 0 p.toList = []

-- The extra initial U records the one possible occurrence starting before the inner path.
private noncomputable def marked (g : DyckWord → Prop) [DecidablePred g]
    (r : ℕ) (prefixed : Bool) (p : DyckWord) : Polynomial ℤ :=
  if g p then Polynomial.X ^ count r (if prefixed then U :: p.toList else p.toList) else 0

private noncomputable def indicator (g : DyckWord → Prop) [DecidablePred g]
    (r : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if g p ∧ starts r p.toList then 1 else 0

private noncomputable def prefixSeries (g : DyckWord → Prop) [DecidablePred g]
    (r : ℕ) : PowerSeries ℤ := value (enumerator (indicator g r))

local notation "A" => prefixSeries IsNondecreasingDyckPath
local notation "B" => prefixSeries Flat
local notation "F" => fun r => nondecreasingDyckSubwordBivariateGF (List.replicate (r + 1) U)
local notation "T" => fun r => nondecreasingDyckSubwordTotalGF (List.replicate (r + 1) U)

private lemma flat_zero : Flat 0 := rfl

private lemma good_zero : IsNondecreasingDyckPath 0 := by decide

private lemma value_X : value 𝒙 = 𝒛 := PowerSeries.map_X _

private lemma value_enum_marked (g : DyckWord → Prop) [DecidablePred g] (r : ℕ) (f : Bool) :
    value (enumerator (marked g r f)) = prefixSeries g 0 := by
  ext1 n
  simp only [prefixSeries, value, coeff_map, enum_paths, map_sum, indicator, marked]
  apply sum_congr rfl
  intro p _
  by_cases h : g p.val <;> simp [h]

private lemma good_series (r : ℕ) :
    enumerator (marked IsNondecreasingDyckPath r false) = 1 + F r :=
  enum_good_zero _ (count_nil r)

private lemma value_F (r : ℕ) : value (F r) = A 0 - 1 := by
  have h := congrArg value (good_series r)
  rw [value_enum_marked, map_add, map_one] at h
  linear_combination -h

private lemma slope_mul (u v : PowerSeries (Polynomial ℤ)) :
    slope (u * v) = slope u * value v + value u * slope v := by
  ext1 n
  simp only [slope, coeff_mk, coeff_mul, map_add, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
    value, coeff_map, Polynomial.coe_evalRingHom, sum_add_distrib]

private lemma slope_marked (g : DyckWord → Prop) [DecidablePred g] (r : ℕ) :
    slope (enumerator (marked g r true)) =
      slope (enumerator (marked g r false)) + prefixSeries g r := by
  ext1 n
  simp only [slope, prefixSeries, coeff_mk, value, coeff_map, map_add, enum_paths,
    Polynomial.eval_finsetSum, map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : g p.val <;> by_cases h' : starts r p.val.toList <;>
    simp [marked, indicator, h, h', count_up, Polynomial.derivative_X_pow]

private lemma flat_series (r : ℕ) :
    enumerator (marked Flat r false) = 1 + 𝒙 * enumerator (marked Flat r true) := by
  have h (p q : DyckWord) : marked Flat r false (p.nest + q) =
      marked Flat r true p * emptyWeight q +
        (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
    simp only [marked, Bool.false_eq_true, ↓reduceIte, flat_node, count_node, Pi.zero_apply,
      mul_zero, add_zero]
    by_cases hq : q = 0
    · subst q
      simp [emptyWeight, count_zero]
    · simp [emptyWeight, hq]
  have h₀ : marked Flat r false 0 = 1 := by simp [marked, flat_zero, count_zero]
  simpa only [enum_empty, enum_zero, h₀, map_one, mul_one, mul_zero, add_zero] using
    enum_node _ _ _ _ _ h

private lemma subword_total_zero (r : ℕ) :
    nondecreasingDyckSubwordTotal (List.replicate (r + 1) U) 0 = 0 := by
  apply sum_eq_zero
  intro p _
  have h := p.val.two_mul_semilength_eq_length
  rw [p.property, mul_zero, eq_comm, List.length_eq_zero_iff, DyckWord.toList_eq_nil] at h
  change count r p.val.toList = 0
  rw [h, count_zero]

private lemma marked_series (r : ℕ) :
    1 + F r = 1 + 𝒙 * (enumerator (marked IsNondecreasingDyckPath r true) +
      enumerator (marked Flat r true) * F r) := by
  have h (p q : DyckWord) : marked IsNondecreasingDyckPath r false (p.nest + q) =
      marked IsNondecreasingDyckPath r true p * emptyWeight q +
        marked Flat r true p * rightWeight (List.replicate (r + 1) U) q := by
    simp only [marked, good_node, count_node, pow_add, emptyWeight, rightWeight,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hq : q = 0
    · subst q
      simp [count_zero]
    · simp only [hq, ite_false, mul_zero, zero_add]
      split_ifs <;> simp_all
  have h₀ : marked IsNondecreasingDyckPath r false 0 = 1 := by
    simp [marked, good_zero, count_zero]
  simpa only [good_series, enum_empty, enum_right, h₀, map_one, mul_one] using
    enum_node _ _ _ _ _ h

private abbrev fibEven (n : ℕ) : ℤ := Nat.fib (2 * n)

private noncomputable def evenFib : PowerSeries ℤ := PowerSeries.mk fibEven

private lemma fib_rec (n : ℕ) : fibEven (n + 2) = 3 * fibEven (n + 1) - fibEven n := by
  have hf (k : ℕ) : (Nat.fib (k + 2) : ℤ) = Nat.fib k + (Nat.fib (k + 1) : ℤ) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  simp only [fibEven, Nat.mul_add, Nat.mul_one, Nat.reduceMul]
  generalize 2 * n = k
  rw [show k + 4 = (k + 2) + 2 from rfl, hf (k + 2), show k + 2 + 1 = (k + 1) + 2 from rfl,
    hf (k + 1), hf k]
  ring

local notation "Q" => (1 - 3 * 𝒛 + 𝒛 ^ 2)

private lemma evenFib_series : Q * evenFib = 𝒛 := by
  have h : Q * evenFib = evenFib - 𝒛 * (3 * evenFib) + 𝒛 * (𝒛 * evenFib) := by ring
  rw [h]
  ext1 n
  obtain _ | _ | n := n
  · simp [evenFib, fibEven]
  · simp [evenFib, fibEven, coeff_succ_X_mul]
  · simp [evenFib, coeff_succ_X_mul, coeff_X, fib_rec n]

-- At y = 1 the UUU enumerator simply counts all the nonempty paths.
private lemma nonempty_series : A 0 - 1 = (1 - 𝒛) * evenFib := by
  have h := congrArg value nondecreasingDyck_subword_UUU.1
  change value ((1 - 𝒙 * (2 + 𝒚) + 𝒙 ^ 2 * 𝒚) * F 2) = value ((1 - 𝒙 * 𝒚) * 𝒙) at h
  have hY : value 𝒚 = 1 := by simp [value, PowerSeries.map_C]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, value_X, hY, mul_one,
    value_F] at h
  have hQ : Q ≠ 0 := by
    intro e
    have := congrArg PowerSeries.constantCoeff e
    simp at this
  apply mul_left_cancel₀ hQ
  linear_combination h - (1 - 𝒛) * evenFib_series

private lemma flat_shape : (1 - 𝒛) * B 0 = 1 := by
  have h := congrArg value (flat_series 0)
  rw [value_enum_marked, map_add, map_one, map_mul, value_X, value_enum_marked] at h
  linear_combination h

private lemma prefix_empty {g : DyckWord → Prop} [DecidablePred g] (r : ℕ) :
    indicator g (r + 1) 0 = 0 := by
  have h : starts (r + 1) (0 : DyckWord).toList = false := rfl
  simp [indicator, h]

private lemma flat_prefix (r : ℕ) : B (r + 1) = 𝒛 * B r := by
  have h (p q : DyckWord) : indicator Flat (r + 1) (p.nest + q) =
      indicator Flat r p * emptyWeight q +
        (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
    simp only [indicator, flat_node, starts_node, Pi.zero_apply, mul_zero, add_zero]
    by_cases hq : q = 0 <;> simp [emptyWeight, hq]
  have h' := congrArg value (enum_node _ _ _ _ _ h)
  simpa only [prefix_empty, map_zero, zero_add, enum_empty, enum_zero, mul_one, mul_zero,
    add_zero, map_mul, value_X, prefixSeries] using h'

private lemma flat_prefix_pow (r : ℕ) : B r = 𝒛 ^ r * B 0 := by
  induction r with
  | zero => simp
  | succ r ih => rw [flat_prefix, ih, pow_succ']; ring

private lemma good_prefix (r : ℕ) : A (r + 1) = 𝒛 * (A r + B r * (A 0 - 1)) := by
  -- Only the value at y = 1 matters; use a constant nonempty weight in the node equation.
  let nonempty : DyckWord → Polynomial ℤ := fun q =>
    if q ≠ 0 ∧ IsNondecreasingDyckPath q then 1 else 0
  have hnode (p q : DyckWord) : indicator IsNondecreasingDyckPath (r + 1) (p.nest + q) =
      indicator IsNondecreasingDyckPath r p * emptyWeight q + indicator Flat r p * nonempty q := by
    simp only [indicator, good_node, starts_node, emptyWeight, nonempty]
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ite_false, mul_zero, zero_add, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp_all
  have hn : value (enumerator nonempty) = A 0 - 1 := by
    rw [← value_F 0]
    change value (enumerator nonempty) = value (nondecreasingDyckSubwordBivariateGF [U])
    rw [← enum_right]
    ext1 n
    simp only [value, coeff_map, enum_paths, map_sum]
    apply sum_congr rfl
    intro p _
    by_cases hq : p.val = 0 <;> by_cases hg : IsNondecreasingDyckPath p.val <;>
      simp [nonempty, rightWeight, hq, hg]
  have eq := congrArg value (enum_node _ _ _ _ _ hnode)
  simpa only [prefix_empty, map_zero, zero_add, enum_empty, mul_one, map_mul, map_add,
    value_X, hn, prefixSeries] using eq

private lemma good_prefix_pow (r : ℕ) :
    A r = 𝒛 ^ r * (A 0 + (r : ℤ) * B 0 * (A 0 - 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [good_prefix, ih, flat_prefix_pow r, pow_succ', Nat.cast_succ, Int.cast_add, Int.cast_one]
    ring

private lemma flat_slope (r : ℕ) :
    (1 - 𝒛) * slope (enumerator (marked Flat r true)) = B r := by
  have h := congrArg slope (flat_series r)
  rw [slope_add, slope_X, nondecreasingDyck_subword_UUU.slope_one, zero_add] at h
  linear_combination h + slope_marked Flat r

private lemma up_run_series (r : ℕ) : Q * T r =
    𝒛 ^ (r + 1) * ((r : ℤ) + 1 + (1 - (r : ℤ)) * 𝒛) * evenFib + 𝒛 ^ (r + 1) := by
  let P := slope (enumerator (marked Flat r true))
  have d := congrArg slope (marked_series r)
  simp only [slope_add, nondecreasingDyck_subword_UUU.slope_one, zero_add] at d
  rw [slope_X] at d
  simp only [slope_add, slope_mul, value_enum_marked, value_F,
    slope_F _ (subword_total_zero r)] at d
  rw [slope_marked IsNondecreasingDyckPath r, good_series, slope_add,
    nondecreasingDyck_subword_UUU.slope_one, zero_add, slope_F _ (subword_total_zero r)] at d
  change T r = 𝒛 * (T r + A r + (P * (A 0 - 1) + B 0 * T r)) at d
  have h : Q * T r = (1 - 𝒛) * 𝒛 * A r + 𝒛 * B r * (A 0 - 1) := by
    linear_combination (1 - 𝒛) * d + 𝒛 * (T r) * flat_shape +
      𝒛 * (A 0 - 1) * flat_slope r
  rw [h, good_prefix_pow r, flat_prefix_pow r, pow_succ']
  have hA : A 0 = 1 + (1 - 𝒛) * evenFib := by linear_combination nonempty_series
  rw [hA]
  linear_combination (𝒛 * 𝒛 ^ r) * ((r : ℤ) * (1 - 𝒛) + 1) * evenFib * flat_shape +
    (𝒛 * 𝒛 ^ r) * evenFib_series

-- The paper's finite Fibonacci sum telescopes using the even-index recurrence.
private lemma fib_sum_telescopes (r n : ℕ) (h : r + 1 < n) :
    fibEven (n - 2) - ∑ k ∈ Icc 1 (r - 1), (k : ℤ) * fibEven (n - k - 2) =
      (r : ℤ) * fibEven (n - (r + 1)) + (1 - (r : ℤ)) * fibEven (n - (r + 2)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hi := ih (by omega)
      have he : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
        ext k
        simp only [mem_insert, mem_Icc]
        omega
      have hn : r + 1 ∉ Icc 1 r := by simp
      have hf := fib_rec (n - (r + 4))
      rw [show n - (r + 4) + 2 = n - (r + 2) by omega,
        show n - (r + 4) + 1 = n - (r + 3) by omega] at hf
      simp only [Nat.add_sub_cancel, he, sum_insert hn, Nat.cast_succ] at hi ⊢
      rw [show n - (r + 1) - 2 = n - (r + 3) by omega,
        show r + 1 + 1 + 1 = r + 3 by omega, show r + 1 + 1 + 2 = r + 4 by omega]
      rw [show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = r + 3 by omega] at hi
      linear_combination hi + ((r : ℤ) + 1) * hf

private abbrev total (r n : ℕ) : ℤ := nondecreasingDyckSubwordTotal (List.replicate (r + 1) U) n

private lemma coeff_total (r n : ℕ) : coeff n (T r) = total r n := by
  simp [nondecreasingDyckSubwordTotalGF]

private lemma coeff_recurrence (r n : ℕ) :
    coeff n (Q * T r) = total r n - 3 * total r (n - 1) + total r (n - 2) := by
  have h : Q * T r = T r - 𝒛 * (3 * T r) + 𝒛 * (𝒛 * T r) := by ring
  rw [h]
  obtain _ | _ | n := n
  · simp [nondecreasingDyckSubwordTotalGF, total, subword_total_zero]
  · simp [coeff_succ_X_mul, coeff_total, total, subword_total_zero]
  · simp [coeff_succ_X_mul, coeff_total]

private lemma coeff_shift_fib (m n : ℕ) : coeff n (𝒛 ^ m * evenFib) = fibEven (n - m) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · simp [evenFib]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    rfl

private lemma recurrence (r n : ℕ) : total r n - 3 * total r (n - 1) + total r (n - 2) =
    (if n = r + 1 then 1 else 0) +
      ((r : ℤ) + 1) * fibEven (n - (r + 1)) + (1 - (r : ℤ)) * fibEven (n - (r + 2)) := by
  have h : Q * T r = 𝒛 ^ (r + 1) + C ((r : ℤ) + 1) * (𝒛 ^ (r + 1) * evenFib) +
      C (1 - (r : ℤ)) * (𝒛 ^ (r + 2) * evenFib) := by
    rw [up_run_series, map_add, map_sub, map_one, pow_succ' 𝒛 (r + 1)]
    have hc : C (r : ℤ) = ((r : ℤ) : PowerSeries ℤ) := map_intCast C r
    rw [hc]
    ring
  have e := congrArg (coeff n) h
  rwa [coeff_recurrence, map_add, map_add, coeff_X_pow, coeff_C_mul, coeff_C_mul,
    coeff_shift_fib, coeff_shift_fib] at e

private lemma below (r n : ℕ) (hn : n < r + 1) : total r n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      exact_mod_cast subword_total_zero r
    · have e := recurrence r n
      rw [ite_eq_right (by omega), Nat.sub_eq_zero_of_le (show n ≤ r + 1 by omega),
        Nat.sub_eq_zero_of_le (show n ≤ r + 2 by omega), ih (n - 1) (by omega) (by omega),
        ih (n - 2) (by omega) (by omega)] at e
      simpa [fibEven] using e

private lemma diagonal (r : ℕ) : total r (r + 1) = 1 := by
  have h := recurrence r (r + 1)
  rw [below r (r + 1 - 1) (by omega), below r (r + 1 - 2) (by omega),
    Nat.sub_eq_zero_of_le (show r + 1 ≤ r + 2 by omega)] at h
  simpa [fibEven] using h

private lemma above (r n : ℕ) (h : r + 1 < n) : total r n =
    3 * total r (n - 1) - total r (n - 2) + fibEven (n - (r + 1)) + fibEven (n - 2)
      - ∑ k ∈ Icc 1 (r - 1), (k : ℤ) * fibEven (n - k - 2) := by
  have e := recurrence r n
  rw [ite_eq_right (by omega), zero_add] at e
  linear_combination e - fib_sum_telescopes r n h

end nondecreasingDyck_subword_U_pow

/-- **Recurrence for the subword $U^m$ in non-decreasing Dyck paths.** Let $m \ge 1$. Let
$d_w(n)$ be the total number of occurrences of the subword $w$ over all non-decreasing Dyck paths
of semilength $n$, and let $F_k$ be the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$). Then for every
$n > m$,
$$d_{U^m}(n) = 3\,d_{U^m}(n-1) - d_{U^m}(n-2) + F_{2(n-m)} + F_{2(n-2)} -
\sum_{k=1}^{m-2} k\,F_{2(n-k-2)}$$
(the sum is empty when $m \le 2$); moreover $d_{U^m}(n) = 0$ for every $n < m$, and
$d_{U^m}(m) = 1$.

The source writes $n \le m$ for the vanishing case, which contradicts $d_{U^m}(m) = 1$; the
vanishing case is stated for $n < m$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 13
(`jis-2025-25.1.6-thm-13`). -/
public theorem nondecreasingDyck_subword_U_pow (m : ℕ) (hm : 1 ≤ m) :
    (∀ n : ℕ, m < n →
      (nondecreasingDyckSubwordTotal (List.replicate m U) n : ℤ) =
        3 * (nondecreasingDyckSubwordTotal (List.replicate m U) (n - 1) : ℤ)
          - (nondecreasingDyckSubwordTotal (List.replicate m U) (n - 2) : ℤ)
          + (Nat.fib (2 * (n - m)) : ℤ) + (Nat.fib (2 * (n - 2)) : ℤ)
          - ∑ k ∈ Finset.Icc 1 (m - 2), (k : ℤ) * (Nat.fib (2 * (n - k - 2)) : ℤ)) ∧
    (∀ n : ℕ, n < m → nondecreasingDyckSubwordTotal (List.replicate m U) n = 0) ∧
    nondecreasingDyckSubwordTotal (List.replicate m U) m = 1 := by
  obtain _ | r := m
  · omega
  refine ⟨fun n hn => nondecreasingDyck_subword_U_pow.above r n hn, ?_, ?_⟩
  · intro n hn
    exact_mod_cast nondecreasingDyck_subword_U_pow.below r n hn
  · exact_mod_cast nondecreasingDyck_subword_U_pow.diagonal r

namespace nondecreasingDyck_subword_U_D_pow

open Finset PowerSeries
open nondecreasingDyck_subword_UUU (valleys good_node flat_node
  enumerator enum_paths enum_node enum_empty enum_right enum_good_zero
  emptyWeight rightWeight slope coeff_slope slope_add slope_X slope_one slope_F)
open nondecreasingDyck_subword_U_pow (slope_mul)

local notation "value" => PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))

private abbrev downCount (r : ℕ) := dyckSubwordCount (U :: List.replicate (r + 1) D)

private lemma downCount_nil (r : ℕ) : downCount r [] = 0 := rfl

private lemma downCount_up (r : ℕ) (l : List DyckStep) :
    downCount r (U :: l) = downCount r l +
      if List.replicate (r + 1) D <+: l then 1 else 0 := by
  simp [downCount, dyckSubwordCount, List.countP_cons]

private lemma downCount_down (r : ℕ) (l : List DyckStep) :
    downCount r (D :: l) = downCount r l := rfl

private lemma downPrefix_before_up (m : ℕ) (a b : List DyckStep) :
    List.replicate m D <+: (a ++ U :: b) ↔ List.replicate m D <+: a := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    cases a with
    | nil => simp [List.replicate_succ]
    | cons s a => cases s <;> simp [List.replicate_succ, ih]

-- No occurrence starting on the left can consume the first up step of the right word.
private lemma downCount_before_up (r : ℕ) (a b : List DyckStep) :
    downCount r (a ++ U :: b) = downCount r a + downCount r (U :: b) := by
  induction a with
  | nil => simp [downCount_nil]
  | cons s a ih =>
    cases s <;> simp [downCount_up, downCount_down, downPrefix_before_up, ih, Nat.add_right_comm]

private lemma downCount_replicate_down (r k : ℕ) : downCount r (List.replicate k D) = 0 := by
  induction k with
  | zero => exact downCount_nil r
  | succ k ih => rw [List.replicate_succ, downCount_down, ih]

private lemma downCount_end (r k : ℕ) (a : List DyckStep) :
    downCount r (a ++ U :: List.replicate k D) =
      downCount r a + if r + 1 ≤ k then 1 else 0 := by
  rw [downCount_before_up, downCount_up, downCount_replicate_down, zero_add]
  simp [List.prefix_replicate_iff]

private lemma all_up {l : List DyckStep} (h : D ∉ l) : l = List.replicate l.length U :=
  List.eq_replicate_of_mem fun s hs => by cases s <;> simp_all

private lemma all_down {l : List DyckStep} (h : U ∉ l) : l = List.replicate l.length D :=
  List.eq_replicate_of_mem fun s hs => by cases s <;> simp_all

private lemma split_last_up {l : List DyckStep} (h : U ∈ l) :
    ∃ a k, l = a ++ U :: List.replicate k D := by
  induction l with
  | nil => simp at h
  | cons s l ih =>
    by_cases hl : U ∈ l
    · obtain ⟨a, k, ha⟩ := ih hl
      exact ⟨s :: a, k, congrArg (s :: ·) ha⟩
    · have hs : s = U := by simpa [eq_comm, hl] using h
      exact ⟨[], l.length, by rw [hs]; exact congrArg (U :: ·) (all_down hl)⟩

private lemma last_down (p : DyckWord) (hp : p ≠ 0) : p.toList.getLast? = some D := by
  rw [List.getLast?_eq_some_getLast (DyckWord.toList_ne_nil.mpr hp), p.getLast_eq_D]

private lemma split_last_peak (p : DyckWord) (hp : p ≠ 0) :
    ∃ a k, p.toList = a ++ U :: List.replicate (k + 1) D := by
  have hu : U ∈ p.toList := by
    let h := DyckWord.toList_ne_nil.mpr hp
    rw [← p.head_eq_U h]
    exact List.head_mem h
  obtain ⟨a, k, hk⟩ := split_last_up hu
  cases k with
  | zero =>
    have hd := last_down p hp
    simp [hk] at hd
  | succ k => exact ⟨a, k, hk⟩

private lemma lastPeak_end (p : DyckWord) (a : List DyckStep) (k : ℕ)
    (h : p.toList = a ++ U :: List.replicate (k + 1) D) :
    dyckLastPeakHeight p.toList = some (k + 1) := by
  let l := p.toList
  let peak (i : ℕ) := decide (l[i]? = some U ∧ l[i + 1]? = some D)
  have hs (j : ℕ) : peak (a.length + j) = decide (j = 0) := by
    have hget (j : ℕ) : l[a.length + j]? = (U :: List.replicate (k + 1) D)[j]? := by
      simp only [l, h, List.getElem?_append_right (by omega : a.length ≤ a.length + j),
        Nat.add_sub_cancel_left]
    simp only [peak, hget, show a.length + j + 1 = a.length + (j + 1) from by omega]
    cases j with
    | zero => rfl
    | succ j => simp [List.getElem?_replicate]
  have hr : l.length = a.length + (k + 2) := by simp [l, h]
  have hf : ((List.range l.length).filter peak).getLast? = some a.length := by
    have h₀ : ((List.range (k + 2)).filter fun j => decide (j = 0)) = [0] := by
      rw [show k + 2 = (k + 1) + 1 from rfl, List.range_succ_eq_map]
      simp [List.filter_map, Function.comp_def]
    rw [hr, List.range_add, List.filter_append, List.filter_map]
    simp only [Function.comp_def, hs, h₀]
    simp
  have ht : l.take (a.length + 1) = a ++ [U] := by simp [l, h, List.take_append]
  have hb := p.count_U_eq_count_D
  rw [h] at hb
  simp [List.count_replicate, show (D == U) = false from rfl] at hb
  change ((List.range l.length).filter peak).getLast?.map _ = _
  rw [hf, Option.map_some, ht]
  simp
  omega

private lemma downCount_nest (r : ℕ) (p : DyckWord) :
    downCount r p.nest.toList = downCount r p.toList +
      (if dyckLastPeakHeight p.toList = some r then 1 else 0) +
      if p = 0 ∧ r = 0 then 1 else 0 := by
  by_cases hp : p = 0
  · subst p
    change downCount r (U :: List.replicate 1 D) = _
    simpa [downCount_nil, dyckLastPeakHeight, show (0 : DyckWord).toList = [] from rfl] using
      downCount_end r 1 []
  · have hu : ∃ b, p.toList = U :: b := by
      let h := DyckWord.toList_ne_nil.mpr hp
      exact ⟨p.toList.tail, by rw [← p.head_eq_U h, List.cons_head_tail]⟩
    obtain ⟨a, k, hk⟩ := split_last_peak p hp
    have h0 : ¬ List.replicate (r + 1) D <+: (p.toList ++ [D]) := by
      obtain ⟨b, hb⟩ := hu
      simp [hb, List.replicate_succ]
    change downCount r (U :: (p.toList ++ [D])) = _
    rw [downCount_up, ite_eq_right h0, add_zero, lastPeak_end p a k hk]
    simp only [hp, false_and, ite_false, add_zero, Option.some.injEq]
    have he : p.toList ++ [D] = a ++ U :: List.replicate (k + 2) D := by
      rw [hk, List.replicate_succ' (n := k + 1) (a := D)]
      simp only [List.append_assoc, List.cons_append]
    rw [he, hk, downCount_end, downCount_end]
    split_ifs <;> omega

private lemma downCount_node (r : ℕ) (p q : DyckWord) :
    downCount r (p.nest + q).toList = downCount r p.nest.toList + downCount r q.toList := by
  by_cases hq : q = 0
  · subst q; simp [show (0 : DyckWord).toList = [] from rfl, downCount_nil]
  · let h := DyckWord.toList_ne_nil.mpr hq
    have he : q.toList = U :: q.toList.tail := by
      rw [← q.head_eq_U h, List.cons_head_tail]
    change downCount r (p.nest.toList ++ q.toList) = _
    rw [he, downCount_before_up]

private def pyramid : ℕ → DyckWord
  | 0 => 0
  | k + 1 => (pyramid k).nest

private lemma pyramid_length (k : ℕ) : (pyramid k).semilength = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pyramid, ih]

private lemma pyramid_list (k : ℕ) :
    (pyramid k).toList = List.replicate k U ++ List.replicate k D := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change U :: ((pyramid k).toList ++ [D]) = _
    rw [ih, List.replicate_succ (n := k) (a := U), List.replicate_succ' (n := k) (a := D)]
    simp only [List.cons_append, List.append_assoc]

private abbrev Flat (p : DyckWord) : Prop := valleys 0 p.toList = []

private lemma flat_pyramid (k : ℕ) : Flat (pyramid k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := (flat_node (pyramid k) 0).2 ⟨ih, rfl⟩
    simpa [pyramid] using h

private lemma eq_pyramid (p : DyckWord) (hp : Flat p) : p = pyramid p.semilength := by
  by_cases h : p = 0
  · subst p; rfl
  · rw [← DyckWord.nest_insidePart_add_outsidePart h] at hp
    obtain ⟨hi, ho⟩ := (flat_node _ _).mp hp
    have hlen := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
    rw [ho, DyckWord.semilength_zero, add_zero] at hlen
    calc
      p = p.insidePart.nest + p.outsidePart := (DyckWord.nest_insidePart_add_outsidePart h).symm
      _ = (pyramid p.insidePart.semilength).nest := by
        rw [ho, add_zero]
        exact congrArg DyckWord.nest (eq_pyramid _ hi)
      _ = pyramid p.semilength := by rw [← hlen]; rfl
termination_by p.semilength
decreasing_by exact DyckWord.semilength_insidePart_lt h

private lemma pyramid_good (k : ℕ) : IsNondecreasingDyckPath (pyramid k) := by
  induction k with
  | zero => decide
  | succ k ih => simpa [pyramid] using (good_node (pyramid k) 0).2 (by simpa using ih)

private lemma downCount_replicate_up (r k : ℕ) : downCount r (List.replicate k U) = 0 := by
  induction k with
  | zero => exact downCount_nil r
  | succ k ih =>
    rw [List.replicate_succ, downCount_up, ih, ite_eq_right, add_zero]
    simp [List.prefix_replicate_iff, List.replicate_succ]

private lemma downCount_pyramid (r k : ℕ) :
    downCount r (pyramid k).toList = if r + 1 ≤ k then 1 else 0 := by
  cases k with
  | zero => simp [pyramid, downCount_nil, show (0 : DyckWord).toList = [] from rfl]
  | succ k =>
    rw [pyramid_list, List.replicate_succ' (n := k) (a := U)]
    simpa [List.append_assoc, downCount_replicate_up] using
      downCount_end r (k + 1) (List.replicate k U)

private lemma downCount_pos_split {r : ℕ} {l : List DyckStep} (h : 0 < downCount r l) :
    ∃ a b, l = a ++ (U :: List.replicate (r + 1) D) ++ b := by
  obtain ⟨t, ht, hb⟩ := List.countP_pos_iff.mp h
  obtain ⟨a, ha⟩ := (List.mem_tails _ _).mp ht
  obtain ⟨b, hb⟩ := List.isPrefixOf_iff_prefix.mp hb
  exact ⟨a, b, by rw [← ha, ← hb, List.append_assoc]⟩

private lemma below (r n : ℕ) (hn : n < r + 1) :
    nondecreasingDyckSubwordTotal (U :: List.replicate (r + 1) D) n = 0 := by
  apply sum_eq_zero
  intro p _
  by_contra! h
  obtain ⟨a, b, hp⟩ := downCount_pos_split (Nat.pos_of_ne_zero h)
  have hd := p.val.semilength_eq_count_D
  rw [p.property, hp] at hd
  simp [List.count_append] at hd
  omega

private lemma eq_pyramid_of_downCount_pos (r : ℕ) (p : DyckWord)
    (hl : p.semilength = r + 1) (hc : 0 < downCount r p.toList) : p = pyramid (r + 1) := by
  obtain ⟨a, b, hp⟩ := downCount_pos_split hc
  have hd := p.semilength_eq_count_D
  rw [hl, hp] at hd
  simp [List.count_append] at hd
  have ha : D ∉ a := List.count_eq_zero.mp (by omega)
  have hb : D ∉ b := List.count_eq_zero.mp (by omega)
  have hn : p ≠ 0 := by rintro rfl; simp at hl
  have hl' := last_down p hn
  have hb₀ : b = [] := by
    by_contra h
    rw [hp, List.getLast?_append_of_ne_nil _ h] at hl'
    exact hb (List.mem_of_getLast? hl')
  rw [hb₀, List.append_nil, all_up ha] at hp
  have hu : p.toList.count U = r + 1 := hl
  rw [hp] at hu
  have hlen : a.length = r := by
    simpa [List.count_replicate, show (D == U) = false from rfl] using hu
  apply DyckWord.ext
  rw [hp, pyramid_list, hlen, List.replicate_succ' (n := r) (a := U)]
  simp only [List.append_assoc, List.singleton_append]

private lemma diagonal (r : ℕ) :
    nondecreasingDyckSubwordTotal (U :: List.replicate (r + 1) D) (r + 1) = 1 := by
  let p : {p : DyckWord // p.semilength = r + 1} := ⟨pyramid (r + 1), pyramid_length _⟩
  have hp : p ∈ nondecreasingDyckWords (r + 1) := by
    simpa [p, nondecreasingDyckWords] using pyramid_good (r + 1)
  rw [nondecreasingDyckSubwordTotal, sum_eq_single_of_mem p hp]
  · simp [p, downCount_pyramid]
  · intro q _ hq
    by_contra! h
    exact hq (Subtype.ext (eq_pyramid_of_downCount_pos r q.val q.property (Nat.pos_of_ne_zero h)))

private noncomputable def mark (g : DyckWord → Prop) [DecidablePred g]
    (score : DyckWord → ℕ) (p : DyckWord) : Polynomial ℤ :=
  if g p then Polynomial.X ^ score p else 0

private lemma value_mark (g : DyckWord → Prop) [DecidablePred g]
    (a b : DyckWord → ℕ) :
    value (enumerator (mark g a)) = value (enumerator (mark g b)) := by
  ext1 n
  simp only [coeff_map, enum_paths, map_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : g p.val <;> simp [mark, h]

private lemma coeff_slope_mark (g : DyckWord → Prop) [DecidablePred g]
    (a : DyckWord → ℕ) (n : ℕ) :
    coeff n (slope (enumerator (mark g a))) =
      ∑ p : {p : DyckWord // p.semilength = n}, if g p.val then (a p.val : ℤ) else 0 := by
  simp only [coeff_slope, enum_paths, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro p _
  by_cases h : g p.val <;> simp [mark, h, Polynomial.derivative_X_pow]

local notation "F" => fun r => nondecreasingDyckSubwordBivariateGF (U :: List.replicate (r + 1) D)
local notation "T" => fun r => nondecreasingDyckSubwordTotalGF (U :: List.replicate (r + 1) D)
local notation "L" => fun r => PowerSeries.mk fun n => (nondecreasingDyckLastPeakCount n r : ℤ)
local notation "Q" => (1 - 3 * 𝒛 + 𝒛 ^ 2)

private noncomputable def goodWrap (r : ℕ) : PowerSeries (Polynomial ℤ) :=
  enumerator (mark IsNondecreasingDyckPath fun p => downCount r p.nest.toList)

private noncomputable def flatWrap (r : ℕ) : PowerSeries (Polynomial ℤ) :=
  enumerator (mark Flat fun p => downCount r p.nest.toList)

-- First return: an empty right part allows any good inner path; otherwise the inner path is flat.
private lemma first_return_series (r : ℕ) :
    1 + F r = 1 + 𝒙 * (goodWrap r + flatWrap r * F r) := by
  let score (p : DyckWord) := downCount r p.toList
  let wrap (p : DyckWord) := downCount r p.nest.toList
  have h (p q : DyckWord) : mark IsNondecreasingDyckPath score (p.nest + q) =
      mark IsNondecreasingDyckPath wrap p * (if q = 0 then 1 else 0) +
        mark Flat wrap p * (if q = 0 then 0 else mark IsNondecreasingDyckPath score q) := by
    simp only [mark, good_node, score, wrap, downCount_node, pow_add]
    by_cases hq : q = 0
    · subst q
      simp [show (0 : DyckWord).toList = [] from rfl, downCount_nil]
    · simp only [hq, ite_false, mul_zero, zero_add]
      split_ifs <;> simp_all
  have hs : enumerator (mark IsNondecreasingDyckPath score) = 1 + F r :=
    enum_good_zero _ (downCount_nil r)
  have h₀ : mark IsNondecreasingDyckPath score 0 = 1 := by
    simp [mark, score, show IsNondecreasingDyckPath 0 from by decide,
      show (0 : DyckWord).toList = [] from rfl, downCount_nil]
  simpa only [hs, enum_empty, enum_right, h₀, map_one, mul_one, goodWrap, flatWrap, wrap] using
    enum_node _ _ emptyWeight _ (rightWeight (U :: List.replicate (r + 1) D)) h

private lemma sum_flat (n : ℕ) (f : DyckWord → ℤ) :
    (∑ p : {p : DyckWord // p.semilength = n}, if Flat p.val then f p.val else 0) =
      f (pyramid n) := by
  let p : {p : DyckWord // p.semilength = n} := ⟨pyramid n, pyramid_length _⟩
  rw [Finset.sum_eq_single p]
  · simp [p, flat_pyramid]
  · intro q _ hq
    apply ite_eq_right
    intro h
    exact hq (Subtype.ext ((eq_pyramid q.val h).trans (congrArg pyramid q.property)))
  · simp

private noncomputable def flatSeries : PowerSeries ℤ := PowerSeries.mk fun _ => 1

private lemma flat_value (r : ℕ) : value (flatWrap r) = flatSeries := by
  rw [flatWrap, value_mark Flat _ (fun _ => 0)]
  ext1 n
  simp only [coeff_map, enum_paths, map_sum, flatSeries, coeff_mk, mark, pow_zero]
  trans ∑ p : {p : DyckWord // p.semilength = n}, if Flat p.val then (1 : ℤ) else 0
  · apply sum_congr rfl
    intro p _
    split <;> simp
  · exact sum_flat n (fun _ => 1)

private lemma flat_shape : (1 - 𝒛) * flatSeries = 1 := by
  rw [sub_mul, one_mul]
  ext1 n
  cases n <;> simp [flatSeries, coeff_succ_X_mul]

private lemma flat_slope (r : ℕ) : slope (flatWrap r) = 𝒛 ^ r * flatSeries := by
  ext1 n
  rw [flatWrap, coeff_slope_mark, sum_flat n (fun p => (downCount r p.nest.toList : ℤ))]
  change (downCount r (pyramid (n + 1)).toList : ℤ) = _
  rw [downCount_pyramid, coeff_X_pow_mul']
  simp [flatSeries]

private lemma good_slope (r : ℕ) :
    slope (goodWrap r) = T r + L r + PowerSeries.C (if r = 0 then (1 : ℤ) else 0) := by
  ext1 n
  rw [goodWrap, coeff_slope_mark]
  simp only [downCount_nest, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_add_zero, sum_add_distrib, map_add, nondecreasingDyckSubwordTotalGF, coeff_mk,
    nondecreasingDyckSubwordTotal, Nat.cast_sum, nondecreasingDyckLastPeakCount]
  congr 1
  · congr 1
    · rw [nondecreasingDyckWords, sum_filter]
    · simp only [nondecreasingDyckWords, card_filter, Nat.cast_sum, sum_filter, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
  · cases n with
    | zero =>
      let p : {p : DyckWord // p.semilength = 0} := ⟨0, rfl⟩
      rw [sum_eq_single p]
      · simp [p, show IsNondecreasingDyckPath 0 from by decide]
      · intro q _ hq
        have h : q.val ≠ 0 := fun h => hq (Subtype.ext h)
        simp [h]
      · simp
    | succ n =>
      rw [coeff_succ_C]
      apply sum_eq_zero
      intro p _
      have h : p.val ≠ 0 := fun hp => by simpa [hp] using p.property
      simp [h]

private noncomputable def nonemptySeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  if n = 0 then 0 else (nondecreasingDyckWords n).card

private lemma value_F (w : List DyckStep) :
    value (nondecreasingDyckSubwordBivariateGF w) = nonemptySeries := by
  ext1 n
  by_cases h : n = 0 <;>
    simp [nondecreasingDyckSubwordBivariateGF, nonemptySeries, coeff_map, h, map_sum]

private lemma fibOdd_rec (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 * (n + 2) - 1) : ℤ) =
      3 * (Nat.fib (2 * (n + 1) - 1) : ℤ) - (Nat.fib (2 * n - 1) : ℤ) := by
  have hf (k : ℕ) : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + Nat.fib (k + 1) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  let k := 2 * n - 1
  rw [show 2 * (n + 2) - 1 = (k + 2) + 2 by dsimp [k]; omega,
    show 2 * (n + 1) - 1 = k + 2 by dsimp [k]; omega, hf (k + 2),
    show k + 2 + 1 = (k + 1) + 2 by omega, hf (k + 1), hf k]
  change _ = 3 * _ - (Nat.fib k : ℤ)
  ring

private lemma nonempty_coeff (n : ℕ) (hn : 1 ≤ n) :
    coeff n nonemptySeries = (Nat.fib (2 * n - 1) : ℤ) := by
  let fibSeries := PowerSeries.mk fun k => if k = 0 then 0 else (Nat.fib (2 * k - 1) : ℤ)
  have hFib : Q * fibSeries = 𝒛 - 𝒛 ^ 2 := by
    rw [show Q * fibSeries = fibSeries - 𝒛 * (3 * fibSeries) + 𝒛 * (𝒛 * fibSeries) by ring]
    ext1 k
    obtain _ | _ | _ | k := k
    · simp [fibSeries]
    · simp [fibSeries, coeff_succ_X_mul, coeff_X_pow, coeff_X]
    · norm_num [fibSeries, coeff_succ_X_mul, coeff_X_pow, coeff_X, Nat.fib]
    · rw [show k + 1 + 1 + 1 = (k + 1) + 2 by omega]
      simp [fibSeries, coeff_succ_X_mul, coeff_X_pow, coeff_X, fibOdd_rec (k + 1) (by omega)]
  have hN : Q * nonemptySeries = 𝒛 - 𝒛 ^ 2 := by
    have h := congrArg value nondecreasingDyck_subword_UUU.1
    have hY : value 𝒚 = 1 := by simp [PowerSeries.map_C]
    have hX : value 𝒙 = 𝒛 := PowerSeries.map_X _
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, hX, hY, mul_one,
      value_F] at h
    linear_combination h
  have hQ : Q ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  have he := mul_left_cancel₀ hQ (hN.trans hFib.symm)
  rw [he]
  simp [fibSeries, show n ≠ 0 by omega]

-- Multiplying by 1 - x removes the unrestricted pyramid size from the first-return sum.
private lemma recurrence_series (r : ℕ) :
    Q * T r = 𝒛 ^ (r + 1) * nonemptySeries + 𝒛 * (1 - 𝒛) *
      (L r + PowerSeries.C (if r = 0 then (1 : ℤ) else 0)) := by
  have h := congrArg slope (first_return_series r)
  have hs : slope (F r) = T r := slope_F _ (below r 0 (by omega))
  simp only [slope_add, slope_one, zero_add, slope_X] at h
  simp only [slope_mul, hs, good_slope, flat_slope, flat_value, value_F] at h
  rw [pow_succ']
  linear_combination (1 - 𝒛) * h + 𝒛 * (T r + 𝒛 ^ r * nonemptySeries) * flat_shape

private lemma recurrence (r n : ℕ) (hm : r + 1 < n) (hn : 3 ≤ n) :
    (nondecreasingDyckSubwordTotal (U :: List.replicate (r + 1) D) n : ℤ) =
      3 * (nondecreasingDyckSubwordTotal (U :: List.replicate (r + 1) D) (n - 1) : ℤ)
        - (nondecreasingDyckSubwordTotal (U :: List.replicate (r + 1) D) (n - 2) : ℤ)
        + (Nat.fib (2 * (n - (r + 1)) - 1) : ℤ)
        + (nondecreasingDyckLastPeakCount (n - 1) r : ℤ)
        - nondecreasingDyckLastPeakCount (n - 2) r := by
  let T₀ := T r
  let L₀ := L r + PowerSeries.C (if r = 0 then (1 : ℤ) else 0)
  have h : T₀ - 𝒛 * (3 * T₀) + 𝒛 * (𝒛 * T₀) =
      𝒛 ^ (r + 1) * nonemptySeries + 𝒛 * L₀ - 𝒛 * (𝒛 * L₀) := by
    dsimp only [T₀, L₀]
    linear_combination recurrence_series r
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have he := congrArg (coeff (k + 3)) h
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_ofNat_mul,
    coeff_X_pow_mul', ite_eq_left (Nat.le_of_lt hm), T₀, L₀, coeff_succ_C, add_zero,
    nondecreasingDyckSubwordTotalGF, coeff_mk,
    nonempty_coeff _ (show 1 ≤ k + 3 - (r + 1) by omega)] at he
  rw [show k + 3 - 1 = k + 2 from rfl, show k + 3 - 2 = k + 1 from rfl]
  linear_combination he

end nondecreasingDyck_subword_U_D_pow

/-- **Recurrence for the subword $UD^m$ in non-decreasing Dyck paths.** Let $m \ge 1$. Let
$d_w(n)$ be the total number of occurrences of the subword $w$ over all non-decreasing Dyck paths
of semilength $n$, let $l_{n,k}$ be the number of non-decreasing Dyck paths of semilength $n$
whose last peak has height $k$, and let $F_k$ be the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$).
Then for every $n$ with $n > m$ and $n \ge 3$,
$$d_{UD^m}(n) = 3\,d_{UD^m}(n-1) - d_{UD^m}(n-2) + F_{2(n-m)-1} + l_{n-1,m-1} - l_{n-2,m-1};$$
moreover $d_{UD^m}(n) = 0$ for every $n < m$, and $d_{UD^m}(m) = 1$.

The source states the recurrence for $n \ge m$; $n = m$ is the separately stated initial value,
and the added condition $n \ge 3$ excludes only $(m, n) = (1, 2)$, where $d_{UD}(2) = 3$ but the
right side is $3 \cdot 1 - 0 + F_1 + l_{1,0} - l_{0,0} = 4$ (the empty path has no peak).

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 16
(`jis-2025-25.1.6-thm-16`). -/
public theorem nondecreasingDyck_subword_U_D_pow (m : ℕ) (hm : 1 ≤ m) :
    (∀ n : ℕ, m < n → 3 ≤ n →
      (nondecreasingDyckSubwordTotal (U :: List.replicate m D) n : ℤ) =
        3 * (nondecreasingDyckSubwordTotal (U :: List.replicate m D) (n - 1) : ℤ)
          - (nondecreasingDyckSubwordTotal (U :: List.replicate m D) (n - 2) : ℤ)
          + (Nat.fib (2 * (n - m) - 1) : ℤ)
          + (nondecreasingDyckLastPeakCount (n - 1) (m - 1) : ℤ)
          - (nondecreasingDyckLastPeakCount (n - 2) (m - 1) : ℤ)) ∧
    (∀ n : ℕ, n < m → nondecreasingDyckSubwordTotal (U :: List.replicate m D) n = 0) ∧
    nondecreasingDyckSubwordTotal (U :: List.replicate m D) m = 1 := by
  obtain _ | r := m
  · omega
  exact ⟨fun n hm hn => nondecreasingDyck_subword_U_D_pow.recurrence r n hm hn,
    nondecreasingDyck_subword_U_D_pow.below r, nondecreasingDyck_subword_U_D_pow.diagonal r⟩

namespace nondecreasingDyck_subword_DDD

open PowerSeries
open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_empty
  enum_zero enum_good_zero enum_mark emptyWeight value slope slope_add slope_sub slope_X slope_Y
  slope_one slope_F total closedForm closedForm_rec)
open nondecreasingDyck_subword_U_pow (slope_mul value_X)
open nondecreasingDyck_subword_U_D_pow (downPrefix_before_up)

private abbrev occurrences := dyckSubwordCount [D, D, D]

private lemma occurrences_up (l : List DyckStep) : occurrences (U :: l) = occurrences l := rfl

private lemma occurrences_down (l : List DyckStep) :
    occurrences (D :: l) = occurrences l + if List.replicate 2 D <+: l then 1 else 0 := by
  simp [occurrences, dyckSubwordCount, List.countP_cons, List.replicate_succ]

private lemma occurrences_before_up (l q : List DyckStep) :
    occurrences (l ++ U :: q) = occurrences l + occurrences (U :: q) := by
  induction l with
  | nil => simp [show occurrences [] = 0 from rfl]
  | cons s l ih =>
    cases s with
    | U => simpa only [List.cons_append, occurrences_up] using ih
    | D =>
      rw [List.cons_append, occurrences_down, occurrences_down]
      simp only [downPrefix_before_up, ih, Nat.add_right_comm]

-- The extra closing down step is attached to the last descent, not the first return.
private def countFrom (t : ℕ) (p : DyckWord) : ℕ :=
  occurrences (p.toList ++ List.replicate t D)

private lemma countFrom_node (t : ℕ) (p q : DyckWord) :
    countFrom t (p.nest + q) = if q = 0 then countFrom (t + 1) p
      else countFrom 1 p + countFrom t q := by
  change occurrences ((p.nest.toList ++ q.toList) ++ List.replicate t D) = _
  rw [List.append_assoc]
  by_cases hq : q = 0
  · subst q
    simp only [ite_true, show (0 : DyckWord).toList = [] from rfl]
    change occurrences ((U :: (p.toList ++ [D])) ++ ([] ++ List.replicate t D)) = _
    simp only [List.cons_append, occurrences_up, List.append_assoc, List.nil_append,
      countFrom, List.replicate_succ]
  · simp only [hq, ite_false]
    have h : q.toList = U :: q.toList.tail := by
      rw [← q.head_eq_U (DyckWord.toList_ne_nil.mpr hq), List.cons_head_tail]
    have he : q.toList ++ List.replicate t D = U :: (q.toList.tail ++ List.replicate t D) := by
      conv_lhs => rw [h, List.cons_append]
    have hp : occurrences p.nest.toList = countFrom 1 p := occurrences_up _
    rw [he, occurrences_before_up, ← he, hp]
    rfl

-- Once two down steps have been attached, attaching a third adds exactly one mark.
private lemma occurrences_three (l : List DyckStep) :
    occurrences (l ++ [D, D, D]) = occurrences (l ++ [D, D]) + 1 := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h : List.replicate 2 D <+: l ++ [D, D, D] ↔ List.replicate 2 D <+: l ++ [D, D] := by
      cases l with
      | nil => simp [List.replicate_succ]
      | cons a l => cases l <;> simp [List.replicate_succ]
    cases s with
    | U => simpa only [List.cons_append, occurrences_up] using ih
    | D =>
      simp only [List.cons_append, occurrences_down, ih, h]
      omega

private noncomputable def goodWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ countFrom t p else 0

private noncomputable def flatWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if valleys 0 p.toList = [] then Polynomial.X ^ countFrom t p else 0

local notation "G" t:arg => enumerator (goodWeight t)
local notation "P" t:arg => enumerator (flatWeight t)
local notation "F" => nondecreasingDyckSubwordBivariateGF [D, D, D]
local notation "T" => nondecreasingDyckSubwordTotalGF [D, D, D]

private lemma countFrom_empty (t : ℕ) (ht : t ≤ 2) : countFrom t 0 = 0 := by
  interval_cases t <;> rfl

private lemma good_rec (t : ℕ) (ht : t ≤ 2) : G t = 1 + 𝒙 * (G (t + 1) + P 1 * (G t - 1)) := by
  let w q := if q = 0 then 0 else goodWeight t q
  have hw : enumerator w = G t - 1 := by
    rw [← enum_empty]
    ext1 n
    simp only [map_sub, enumerator, coeff_mk, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : DyckWord.ofTree q = 0 <;>
      simp [w, emptyWeight, h, goodWeight, show IsNondecreasingDyckPath 0 from by decide,
        countFrom_empty t ht]
  have hnode (p q : DyckWord) : goodWeight t (p.nest + q) =
      goodWeight (t + 1) p * emptyWeight q + flatWeight 1 p * w q := by
    simp only [goodWeight, flatWeight, emptyWeight, w, good_node, countFrom_node]
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ite_false, mul_zero, zero_add, pow_add]
      split_ifs <;> simp_all
  conv_lhs => rw [enum_node _ _ _ _ _ hnode]
  rw [enum_empty, hw, mul_one]
  simp [goodWeight, show IsNondecreasingDyckPath 0 from by decide, countFrom_empty t ht]

private lemma flat_rec (t : ℕ) (ht : t ≤ 2) : P t = 1 + 𝒙 * P (t + 1) := by
  have hnode (p q : DyckWord) : flatWeight t (p.nest + q) =
      flatWeight (t + 1) p * emptyWeight q +
        (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
    simp only [flatWeight, flat_node, countFrom_node, emptyWeight, Pi.zero_apply,
      mul_zero, add_zero]
    by_cases hq : q = 0 <;> simp [hq]
  rw [enum_node _ _ _ _ _ hnode, enum_empty, enum_zero]
  simp [flatWeight, show valleys 0 (0 : DyckWord).toList = [] from rfl, countFrom_empty t ht]

private lemma good_three : G 3 = 𝒚 * G 2 := by
  apply enum_mark
  intro p
  simp [goodWeight, countFrom, occurrences_three, pow_succ, mul_ite, mul_comm]

private lemma flat_three : P 3 = 𝒚 * P 2 := by
  apply enum_mark
  intro p
  simp [flatWeight, countFrom, occurrences_three, pow_succ, mul_ite, mul_comm]

private lemma good_zero : G 0 = 1 + F := by
  rw [show goodWeight 0 = (fun p => if IsNondecreasingDyckPath p then
      Polynomial.X ^ occurrences p.toList else 0) by
    funext p
    simp [goodWeight, countFrom]]
  exact enum_good_zero [D, D, D] rfl

local notation "A" => (1 - 𝒙 * (1 + 𝒚) - 𝒙 ^ 2 * (1 - 𝒚))
local notation "B" => (1 - 𝒙 * (1 + 2 * 𝒚) - 𝒙 ^ 2 * (1 - 𝒚 - 𝒚 ^ 2))
local notation "R" => (𝒙 * (1 - 𝒙 * 𝒚) * (1 - 2 * 𝒙 * 𝒚 - 𝒙 ^ 2 * (1 - 𝒚 ^ 2)))

private lemma bivariate : A * B * F = R := by
  have p₁ := flat_rec 1 (by decide)
  have p₂ := flat_rec 2 (by decide)
  rw [flat_three] at p₂
  -- `x * P 1` is the series for a nonempty pyramid. Clear its geometric denominator.
  have hp : (1 - 𝒙 * 𝒚) * (1 - 𝒙 * P 1) = A := by
    linear_combination -𝒙 * (1 - 𝒙 * 𝒚) * p₁ - 𝒙 ^ 2 * p₂
  have hg (t : ℕ) (ht : t ≤ 2) : A * (G t - 1) = 𝒙 * (1 - 𝒙 * 𝒚) * G (t + 1) := by
    linear_combination (1 - 𝒙 * 𝒚) * good_rec t ht - (G t - 1) * hp
  have h₀ := hg 0 (by decide)
  have h₁ := hg 1 (by decide)
  have h₂ := hg 2 (by decide)
  rw [good_zero] at h₀
  rw [good_three] at h₂
  have h₂' : B * G 2 = A := by linear_combination h₂
  have hA : A ≠ 0 := by
    intro h
    have e := congrArg PowerSeries.constantCoeff h
    simp at e
  have h₁' : B * (G 1 - 1) = 𝒙 * (1 - 𝒙 * 𝒚) := by
    apply mul_left_cancel₀ hA
    linear_combination B * h₁ + 𝒙 * (1 - 𝒙 * 𝒚) * h₂'
  linear_combination B * h₀ + 𝒙 * (1 - 𝒙 * 𝒚) * h₁'

private lemma value_Y : value 𝒚 = 1 := by simp [value, PowerSeries.map_C]

private lemma slope_x : slope 𝒙 = 0 := by simpa [slope_one] using slope_X 1

private lemma slope_y : slope 𝒚 = 1 := by simpa [slope_one] using slope_Y 1

local notation "Q" => (1 - 3 * 𝒛 + 𝒛 ^ 2)
local notation "L" => (1 - 2 * 𝒛)
local notation "N" => (𝒛 ^ 3 * (1 - 2 * 𝒛 + 𝒛 ^ 2 - 𝒛 ^ 3))

private lemma totalGF : L * Q ^ 2 * T = N := by
  have vA : value A = L := by
    simp only [map_sub, map_mul, map_pow, map_add, map_one, value_X, value_Y]
    ring
  have vB : value B = Q := by
    simp only [map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, value_X, value_Y]
    ring
  have vR : value R = L * (𝒛 * (1 - 𝒛)) := by
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, value_X, value_Y]
    ring
  have hL : L ≠ 0 := by
    intro h
    have e := congrArg PowerSeries.constantCoeff h
    simp at e
  have e : Q * value F = 𝒛 * (1 - 𝒛) := by
    apply mul_left_cancel₀ hL
    have hv : value (A * B * F) = value R := congrArg value bivariate
    rw [map_mul, map_mul, vA, vB, vR, mul_assoc] at hv
    exact hv
  have two : (2 : PowerSeries (Polynomial ℤ)) = 1 + 1 := by ring
  have dA : slope A = -𝒛 + 𝒛 ^ 2 := by
    simp only [pow_two, slope_sub, slope_add, slope_mul, slope_one, slope_x, slope_y,
      map_one, map_add, map_sub, map_mul, value_X, value_Y]
    ring
  have dB : slope B = -2 * 𝒛 + 3 * 𝒛 ^ 2 := by
    simp only [two, pow_two, slope_sub, slope_add, slope_mul, slope_one, slope_x, slope_y,
      map_one, map_add, map_sub, map_mul, value_X, value_Y]
    ring
  have dR : slope R = -3 * 𝒛 ^ 2 + 6 * 𝒛 ^ 3 - 2 * 𝒛 ^ 4 := by
    simp only [two, pow_two, slope_sub, slope_add, slope_mul, slope_one, slope_x, slope_y,
      map_one, map_add, map_sub, map_mul, value_X, value_Y]
    ring
  have h := congrArg slope bivariate
  rw [slope_mul (A * B) F, slope_mul A B, map_mul, vA, vB, dA, dB, dR,
    slope_F [D, D, D] (by decide +kernel)] at h
  linear_combination Q * h - ((-𝒛 + 𝒛 ^ 2) * Q + L * (-2 * 𝒛 + 3 * 𝒛 ^ 2)) * e

private lemma total_rec (n : ℕ) : total [D, D, D] (n + 7) =
    8 * total [D, D, D] (n + 6) - 23 * total [D, D, D] (n + 5) +
      28 * total [D, D, D] (n + 4) - 13 * total [D, D, D] (n + 3) +
      2 * total [D, D, D] (n + 2) := by
  have h : T - 𝒛 * (8 * T) + 𝒛 * (𝒛 * (23 * T)) - 𝒛 * (𝒛 * (𝒛 * (28 * T))) +
      𝒛 * (𝒛 * (𝒛 * (𝒛 * (13 * T)))) - 𝒛 * (𝒛 * (𝒛 * (𝒛 * (𝒛 * (2 * T))))) =
      𝒛 ^ 3 - 2 * 𝒛 ^ 4 + 𝒛 ^ 5 - 𝒛 ^ 6 := by
    linear_combination totalGF
  have e := congrArg (coeff (n + 7)) h
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_ofNat_mul, coeff_X_pow,
    show n + 7 ≠ 3 by omega, show n + 7 ≠ 4 by omega, show n + 7 ≠ 5 by omega,
    show n + 7 ≠ 6 by omega, ite_false, mul_zero, add_zero, sub_zero,
    nondecreasingDyckSubwordTotalGF, coeff_mk] at e
  linear_combination e

private def candidate (n : ℕ) : ℤ := closedForm (-8) 10 4 (-6) n + 2 ^ n

-- The extra linear factor in the denominator contributes the `2 ^ n` mode.
private lemma candidate_rec (n : ℕ) : candidate (n + 5) = 8 * candidate (n + 4) -
    23 * candidate (n + 3) + 28 * candidate (n + 2) - 13 * candidate (n + 1) + 2 * candidate n := by
  have h₀ := closedForm_rec (-8) 10 4 (-6) n
  have h₁ := closedForm_rec (-8) 10 4 (-6) (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₁
  simp only [candidate, pow_succ]
  linear_combination h₁ - 2 * h₀

set_option maxRecDepth 4096 in
private lemma initial (n : ℕ) (h₂ : 2 ≤ n) (h₇ : n < 7) :
    4 * total [D, D, D] n = candidate n := by
  interval_cases n <;> decide +kernel

private lemma closed (n : ℕ) (hn : 3 ≤ n) : 4 * total [D, D, D] n = candidate n := by
  suffices ∀ n, 2 ≤ n → 4 * total [D, D, D] n = candidate n from this n (by omega)
  intro n h₂
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₇ : n < 7
    · exact initial n h₂ h₇
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have h := candidate_rec (k + 2)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h
      rw [total_rec k, h]
      linear_combination 8 * ih (k + 6) (by omega) (by omega) -
        23 * ih (k + 5) (by omega) (by omega) + 28 * ih (k + 4) (by omega) (by omega) -
        13 * ih (k + 3) (by omega) (by omega) + 2 * ih (k + 2) (by omega) (by omega)

end nondecreasingDyck_subword_DDD

/-- **The subword $DDD$ in non-decreasing Dyck paths.** Let $F_{DDD}(x, y)$ and $D_{DDD}(x)$ be
the bivariate and univariate generating functions of the subword $DDD$ in non-decreasing Dyck
paths, let $d_{DDD}(n)$ be the total number of occurrences of $DDD$ over all non-decreasing Dyck
paths of semilength $n$, and let $F_n$ and $L_n$ denote the Fibonacci and Lucas numbers. Then
$$(1 - x(1 + y) - x^2(1 - y)) (1 - x(1 + 2y) - x^2(1 - y - y^2)) F_{DDD}(x, y) =
x (1 - xy) (1 - 2xy - x^2(1 - y^2))$$
in $\mathbb{Z}[y][[x]]$,
$$(1 - 2x) (1 - 3x + x^2)^2 D_{DDD}(x) = x^3 (1 - 2x + x^2 - x^3)$$
in $\mathbb{Z}[[x]]$, and for every $n \ge 3$,
$$4 d_{DDD}(n) = (-8n + 10) F_{2n} + (4n - 6) L_{2n} + 2^n.$$

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 10
(`jis-2025-25.1.6-thm-10`). -/
public theorem nondecreasingDyck_subword_DDD :
    ((1 - 𝒙 * (1 + 𝒚) - 𝒙 ^ 2 * (1 - 𝒚)) * (1 - 𝒙 * (1 + 2 * 𝒚) - 𝒙 ^ 2 * (1 - 𝒚 - 𝒚 ^ 2)))
        * nondecreasingDyckSubwordBivariateGF [D, D, D]
        = 𝒙 * (1 - 𝒙 * 𝒚) * (1 - 2 * 𝒙 * 𝒚 - 𝒙 ^ 2 * (1 - 𝒚 ^ 2)) ∧
    ((1 - 2 * 𝒛) * (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [D, D, D]
        = 𝒛 ^ 3 * (1 - 2 * 𝒛 + 𝒛 ^ 2 - 𝒛 ^ 3) ∧
    ∀ n : ℕ, 3 ≤ n →
      4 * (nondecreasingDyckSubwordTotal [D, D, D] n : ℤ) =
        (-8 * (n : ℤ) + 10) * (Nat.fib (2 * n) : ℤ) + (4 * (n : ℤ) - 6) * (lucasNumber (2 * n) : ℤ)
            + 2 ^ n :=
  ⟨nondecreasingDyck_subword_DDD.bivariate, nondecreasingDyck_subword_DDD.totalGF,
    nondecreasingDyck_subword_DDD.closed⟩

-- Flórez, Junes, Montoya, and Ramírez, Theorem 8, printed pp. 10–11.
-- https://cs.uwaterloo.ca/journals/JIS/VOL28/Florez/florez51.pdf#page=10
namespace nondecreasingDyck_subword_DUD

open PowerSeries
open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_empty
  enum_right enum_good_zero enum_mark emptyWeight rightWeight value slope slope_add slope_sub
  slope_X slope_Y slope_one slope_F total closedForm total_rec closedForm_rec)
open nondecreasingDyck_subword_DU (pyramidWeight pyramid_series)

private abbrev occurrences := dyckSubwordCount [D, U, D]

private abbrev startsPeak (p : DyckWord) : Prop := [U, D] <+: p.toList

private lemma occurrences_up (l : List DyckStep) : occurrences (U :: l) = occurrences l := rfl

private lemma occurrences_down (l : List DyckStep) :
    occurrences (D :: l) = occurrences l + if [U, D] <+: l then 1 else 0 := by
  simp [occurrences, dyckSubwordCount, List.countP_cons]

-- Adding a second down step cannot complete DUD across the cut: its middle step must be up.
private lemma occurrences_two_down (l q : List DyckStep) :
    occurrences (l ++ D :: D :: q) = occurrences (l ++ [D]) + occurrences (D :: q) := by
  induction l with
  | nil => simp [occurrences_down, show occurrences [] = 0 from rfl]
  | cons a l ih =>
    cases a with
    | U => simpa only [List.cons_append, occurrences_up] using ih
    | D =>
      have h : [U, D] <+: l ++ D :: D :: q ↔ [U, D] <+: l ++ [D] := by
        cases l with
        | nil => simp
        | cons b l => cases l <;> simp [List.cons_prefix_cons]
      simp only [List.cons_append, occurrences_down, h, ih]
      omega

private lemma count_node (p q : DyckWord) :
    occurrences (p.nest + q).toList = occurrences p.toList + occurrences q.toList +
      (if startsPeak q then 1 else 0) := by
  change occurrences ((U :: (p.toList ++ [D])) ++ q.toList) = _
  rw [List.cons_append, occurrences_up, List.append_assoc, List.singleton_append]
  have h : occurrences (p.toList ++ D :: q.toList) =
      occurrences p.toList + occurrences (D :: q.toList) := by
    by_cases hp : p = 0
    · subst p
      simp only [show (0 : DyckWord).toList = [] from rfl, List.nil_append,
        show occurrences [] = 0 from rfl, zero_add]
    · have hn := DyckWord.toList_ne_nil.mpr hp
      have hs : p.toList.dropLast ++ [D] = p.toList := by
        rw [← p.getLast_eq_D hn, List.dropLast_append_getLast]
      conv_lhs => rw [← hs, List.append_assoc, List.singleton_append]
      rw [occurrences_two_down, hs]
  rw [h, occurrences_down, Nat.add_assoc]

private lemma startsPeak_node (p q : DyckWord) : startsPeak (p.nest + q) ↔ p = 0 := by
  change [U, D] <+: (U :: (p.toList ++ [D])) ++ q.toList ↔ p = 0
  rw [List.cons_append, List.append_assoc, List.singleton_append, List.cons_prefix_cons]
  by_cases hp : p = 0
  · subst p
    simp [show (0 : DyckWord).toList = [] from rfl]
  · have hn := DyckWord.toList_ne_nil.mpr hp
    have hh : U :: p.toList.tail = p.toList := by
      simpa only [p.head_eq_U hn] using List.cons_head_tail hn
    rw [← hh, List.cons_append]
    simp [hp]

private lemma occurrences_flat (p : DyckWord) (hp : valleys 0 p.toList = []) :
    occurrences p.toList = 0 := by
  rw [← DyckWord.ofTree_toTree p] at hp ⊢
  generalize p.toTree = t at hp ⊢
  induction t with
  | nil => rfl
  | node _ l r ih _ =>
    obtain ⟨hl, hr⟩ := (flat_node _ _).mp hp
    rw [DyckWord.ofTree, count_node, hr, ih hl]
    simp [startsPeak, show (0 : DyckWord).toList = [] from rfl,
      show occurrences [] = 0 from rfl]

private noncomputable def weight (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ occurrences p.toList else 0

-- G counts the paths that start with a unit peak. Only these receive a mark when a pyramid
-- is put in front of them, because its closing D supplies the first letter of a new DUD.
private noncomputable def peakWeight (p : DyckWord) : Polynomial ℤ :=
  if startsPeak p then weight p else 0

private noncomputable def markedRight (p : DyckWord) : Polynomial ℤ :=
  rightWeight [D, U, D] p * (if startsPeak p then Polynomial.X else 1)

private lemma not_startsPeak_zero : ¬startsPeak 0 := by decide

private lemma weight_zero : weight 0 = 1 := rfl

private lemma weight_node (p q : DyckWord) :
    weight (p.nest + q) = weight p * emptyWeight q + pyramidWeight p * markedRight q := by
  simp only [weight, good_node, count_node, emptyWeight, pyramidWeight, markedRight, rightWeight]
  by_cases hq : q = 0
  · subst q
    simp [not_startsPeak_zero, show occurrences (0 : DyckWord).toList = 0 from rfl]
  · by_cases hp : valleys 0 p.toList = []
    · have hc := occurrences_flat p hp
      by_cases hg : IsNondecreasingDyckPath q <;> by_cases hs : startsPeak q <;>
        simp [hq, hp, hc, hg, hs, occurrences, pow_succ]
    · simp [hq, hp]

private lemma peakWeight_node (p q : DyckWord) :
    peakWeight (p.nest + q) = emptyWeight p * emptyWeight q + emptyWeight p * markedRight q := by
  rw [peakWeight, if_congr (startsPeak_node p q) rfl rfl, weight_node]
  by_cases hp : p = 0
  · subst p
    simp [emptyWeight, weight_zero, show pyramidWeight 0 = 1 from rfl]
  · simp [emptyWeight, hp]

local notation "F" => nondecreasingDyckSubwordBivariateGF [D, U, D]
local notation "G" => enumerator peakWeight
local notation "M" => enumerator markedRight
local notation "P" => enumerator pyramidWeight
local notation "T" => nondecreasingDyckSubwordTotalGF [D, U, D]

private lemma markedRight_series : M = F - G + 𝒚 * G := by
  rw [← enum_right, ← enum_mark (fun p => Polynomial.X * peakWeight p) peakWeight (fun _ => rfl)]
  ext1 n
  simp only [map_add, map_sub, enumerator, coeff_mk, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  generalize DyckWord.ofTree t = p
  by_cases hp : p = 0
  · subst p
    simp [markedRight, rightWeight, peakWeight, not_startsPeak_zero]
  · by_cases hs : startsPeak p <;>
      simp [markedRight, rightWeight, peakWeight, weight, hp, hs, mul_comm]

private lemma first_return_series : F = 𝒙 + 𝒙 * F + 𝒙 * P * M := by
  have h := enum_node _ _ _ _ _ weight_node
  rw [show enumerator weight = 1 + F from enum_good_zero [D, U, D] rfl,
    enum_empty, weight_zero, map_one, mul_one] at h
  linear_combination h

private lemma peak_series : G = 𝒙 + 𝒙 * M := by
  have h := enum_node _ _ _ _ _ peakWeight_node
  rw [enum_empty, show peakWeight 0 = 0 by simp [peakWeight, not_startsPeak_zero],
    map_zero, zero_add, mul_one, one_mul, mul_add, mul_one] at h
  exact h

local notation "denominator" => (1 - 𝒙 ^ 2 * (1 - 2 * 𝒚) + 𝒙 ^ 3 * (1 - 𝒚) - 𝒙 * (2 + 𝒚))
local notation "numerator" => (𝒙 * (1 - 𝒙 - 𝒙 ^ 2 * (1 - 𝒚)))

private lemma bivariate : denominator * F = numerator := by
  have hF : ((1 - 𝒙) ^ 2 - 𝒙) * F = 𝒙 * (1 - 𝒙) + 𝒙 * (𝒚 - 1) * G := by
    linear_combination (1 - 𝒙) * first_return_series + 𝒙 * M * pyramid_series +
      𝒙 * markedRight_series
  have hG : (1 - 𝒙 * (𝒚 - 1)) * G = 𝒙 + 𝒙 * F := by
    linear_combination peak_series + 𝒙 * markedRight_series
  linear_combination (1 - 𝒙 * (𝒚 - 1)) * hF + 𝒙 * (𝒚 - 1) * hG

local notation "Q" => (1 - 3 * 𝒛 + 𝒛 ^ 2)

private lemma totalGF : Q ^ 2 * T = 𝒛 ^ 2 - 2 * 𝒛 ^ 3 := by
  -- Write the bivariate identity using shifts and marks, then take its value and slope at y = 1.
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) - 𝒙 * (𝒙 * (𝒙 * (1 - 𝒚 * 1))) +
      𝒙 * (F + F + 𝒚 * F) + 𝒙 * (𝒙 * (F - (𝒚 * F + 𝒚 * F))) -
      𝒙 * (𝒙 * (𝒙 * (F - 𝒚 * F))) := by
    linear_combination bivariate
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [D, U, D] (by decide +kernel), map_one] at d
  linear_combination Q * d + (𝒛 - 2 * 𝒛 ^ 2 + 𝒛 ^ 3) * e

private lemma closed (n : ℕ) : 5 * total [D, U, D] n = closedForm 5 1 (-2) 0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide +kernel
    | k + 4 =>
      have hz : coeff (k + 4) (𝒛 ^ 2 - 2 * 𝒛 ^ 3) = 0 := by
        simp [coeff_X_pow, coeff_ofNat_mul, show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega]
      rw [total_rec _ _ totalGF k hz, closedForm_rec]
      linear_combination 6 * ih (k + 3) (by omega) - 11 * ih (k + 2) (by omega) +
        6 * ih (k + 1) (by omega) - ih k (by omega)

end nondecreasingDyck_subword_DUD

/-- **The subword $DUD$ in non-decreasing Dyck paths.** Let $F_{DUD}(x, y)$ and $D_{DUD}(x)$ be
the bivariate and univariate generating functions of the subword $DUD$ in non-decreasing Dyck
paths, let $d_{DUD}(n)$ be the total number of occurrences of $DUD$ over all non-decreasing Dyck
paths of semilength $n$, and let $F_n$ and $L_n$ denote the Fibonacci and Lucas numbers. Then
$$(1 - x^2(1 - 2y) + x^3(1 - y) - x(2 + y)) F_{DUD}(x, y) = x (1 - x - x^2(1 - y))$$
in $\mathbb{Z}[y][[x]]$,
$$(1 - 3x + x^2)^2 D_{DUD}(x) = x^2 - 2x^3$$
in $\mathbb{Z}[[x]]$, and for every $n \ge 3$,
$$5 d_{DUD}(n) = (5n + 1) F_{2n} - 2n L_{2n}.$$

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 8
(`jis-2025-25.1.6-thm-8`). -/
public theorem nondecreasingDyck_subword_DUD :
    (1 - 𝒙 ^ 2 * (1 - 2 * 𝒚) + 𝒙 ^ 3 * (1 - 𝒚) - 𝒙 * (2 + 𝒚))
        * nondecreasingDyckSubwordBivariateGF [D, U, D] = 𝒙 * (1 - 𝒙 - 𝒙 ^ 2 * (1 - 𝒚)) ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [D, U, D] = 𝒛 ^ 2 - 2 * 𝒛 ^ 3 ∧
    ∀ n : ℕ, 3 ≤ n →
      5 * (nondecreasingDyckSubwordTotal [D, U, D] n : ℤ) =
        (5 * (n : ℤ) + 1) * (Nat.fib (2 * n) : ℤ) - 2 * (n : ℤ) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_DUD.bivariate, nondecreasingDyck_subword_DUD.totalGF, fun n _ => by
    have h := nondecreasingDyck_subword_DUD.closed n
    unfold nondecreasingDyck_subword_UUU.closedForm at h
    linear_combination h⟩

-- Flórez, Junes, Montoya, and Ramírez, Theorem 7, printed pp. 9–10.
-- https://cs.uwaterloo.ca/journals/JIS/VOL28/Florez/florez51.pdf#page=9
namespace nondecreasingDyck_subword_DUU

open PowerSeries
open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_empty
  enum_right enum_good_zero enum_mark emptyWeight rightWeight value slope slope_add slope_sub
  slope_X slope_Y slope_one slope_F closedForm)
open nondecreasingDyck_subword_DU (pyramidWeight pyramid_series)

private abbrev occurrences := dyckSubwordCount [D, U, U]

private abbrev startsUU (p : DyckWord) : Prop := [U, U] <+: p.toList

private lemma occurrences_up (l : List DyckStep) : occurrences (U :: l) = occurrences l := rfl

private lemma occurrences_down (l : List DyckStep) :
    occurrences (D :: l) = occurrences l + if [U, U] <+: l then 1 else 0 := by
  simp [occurrences, dyckSubwordCount, List.countP_cons]

-- The closing D cannot be either of the last two letters of a DUU. All occurrences
-- starting before it are therefore already in the left word.
private lemma occurrences_append_down (l q : List DyckStep) :
    occurrences (l ++ D :: q) = occurrences l + occurrences (D :: q) := by
  induction l with
  | nil => simp only [List.nil_append, show occurrences [] = 0 from rfl, zero_add]
  | cons a l ih =>
    cases a with
    | U => simpa only [List.cons_append, occurrences_up] using ih
    | D =>
      have h : [U, U] <+: l ++ D :: q ↔ [U, U] <+: l := by
        cases l with
        | nil => simp
        | cons b l => cases l <;> simp [List.cons_prefix_cons]
      simp only [List.cons_append, occurrences_down, h, ih]
      omega

private lemma count_node (p q : DyckWord) :
    occurrences (p.nest + q).toList = occurrences p.toList + occurrences q.toList +
      (if startsUU q then 1 else 0) := by
  change occurrences ((U :: (p.toList ++ [D])) ++ q.toList) = _
  rw [List.cons_append, occurrences_up, List.append_assoc, List.singleton_append,
    occurrences_append_down, occurrences_down, Nat.add_assoc]

-- After the opening U, the next step is the closing D exactly when the interior is empty.
private lemma startsUU_node (p q : DyckWord) : startsUU (p.nest + q) ↔ p ≠ 0 := by
  change [U, U] <+: (U :: (p.toList ++ [D])) ++ q.toList ↔ p ≠ 0
  rw [List.cons_append, List.append_assoc, List.singleton_append, List.cons_prefix_cons]
  by_cases hp : p = 0
  · subst p
    simp [show (0 : DyckWord).toList = [] from rfl]
  · have hn := DyckWord.toList_ne_nil.mpr hp
    have hh : U :: p.toList.tail = p.toList := by
      simpa only [p.head_eq_U hn] using List.cons_head_tail hn
    rw [← hh, List.cons_append]
    simp [hp]

private lemma not_startsUU_zero : ¬startsUU 0 := by decide

private lemma occurrences_flat (p : DyckWord) (hp : valleys 0 p.toList = []) :
    occurrences p.toList = 0 := by
  rw [← DyckWord.ofTree_toTree p] at hp ⊢
  generalize p.toTree = t at hp ⊢
  induction t with
  | nil => rfl
  | node _ l r ih _ =>
    obtain ⟨hl, hr⟩ := (flat_node _ _).mp hp
    rw [DyckWord.ofTree, count_node, hr, ih hl]
    simp [not_startsUU_zero, show occurrences (0 : DyckWord).toList = 0 from rfl]

private noncomputable def weight (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ occurrences p.toList else 0

private noncomputable def uuWeight (p : DyckWord) : Polynomial ℤ :=
  if startsUU p then weight p else 0

private noncomputable def markedRight (p : DyckWord) : Polynomial ℤ :=
  rightWeight [D, U, U] p * (if startsUU p then Polynomial.X else 1)

private lemma weight_node (p q : DyckWord) :
    weight (p.nest + q) = weight p * emptyWeight q + pyramidWeight p * markedRight q := by
  simp only [weight, good_node, count_node, emptyWeight, pyramidWeight, markedRight, rightWeight]
  by_cases hq : q = 0
  · subst q
    simp [not_startsUU_zero, show occurrences (0 : DyckWord).toList = 0 from rfl]
  · by_cases hp : valleys 0 p.toList = []
    · have hc := occurrences_flat p hp
      by_cases hg : IsNondecreasingDyckPath q <;> by_cases hs : startsUU q <;>
        simp [hq, hp, hc, hg, hs, occurrences, pow_succ]
    · simp [hq, hp]

private lemma uuWeight_node (p q : DyckWord) :
    uuWeight (p.nest + q) = rightWeight [D, U, U] p * emptyWeight q +
      (pyramidWeight p - emptyWeight p) * markedRight q := by
  rw [uuWeight, if_congr (startsUU_node p q) rfl rfl, weight_node]
  by_cases hp : p = 0
  · subst p
    simp [emptyWeight, rightWeight, show pyramidWeight 0 = 1 from rfl]
  · simp [hp, emptyWeight, rightWeight, weight]

local notation "F" => nondecreasingDyckSubwordBivariateGF [D, U, U]
local notation "G" => enumerator uuWeight
local notation "M" => enumerator markedRight
local notation "P" => enumerator pyramidWeight
local notation "T" => nondecreasingDyckSubwordTotalGF [D, U, U]

private lemma markedRight_series : M = F - G + 𝒚 * G := by
  rw [← enum_right, ← enum_mark (fun p => Polynomial.X * uuWeight p) uuWeight (fun _ => rfl)]
  ext1 n
  simp only [map_add, map_sub, enumerator, coeff_mk, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  generalize DyckWord.ofTree t = p
  by_cases hp : p = 0
  · subst p
    simp [markedRight, rightWeight, uuWeight, not_startsUU_zero]
  · by_cases hs : startsUU p <;>
      simp [markedRight, rightWeight, uuWeight, weight, hp, hs, occurrences, mul_comm]

private lemma first_return_series : F = 𝒙 + 𝒙 * F + 𝒙 * P * M := by
  have h := enum_node _ _ _ _ _ weight_node
  rw [show enumerator weight = 1 + F from enum_good_zero [D, U, U] rfl,
    enum_empty, show weight 0 = 1 from rfl, map_one, mul_one] at h
  linear_combination h

-- For G the interior is nonempty: it is arbitrary if the suffix is empty, and a
-- nonempty pyramid otherwise. Substituting for F recovers the paper's equation for G.
private lemma uu_series : G = 𝒙 * (F + (P - 1) * M) := by
  have h := enum_node _ _ _ _ _ uuWeight_node
  have hP : enumerator (fun p => pyramidWeight p - emptyWeight p) = P - 1 := by
    rw [← enum_empty]
    ext1 n
    simp [enumerator, Finset.sum_sub_distrib]
  rw [hP, enum_empty, enum_right, show uuWeight 0 = 0 by simp [uuWeight, not_startsUU_zero],
    map_zero, zero_add, mul_one] at h
  exact h

local notation "A" => (1 - 3 * 𝒙 + 𝒙 ^ 2 * (3 - 2 * 𝒚) - 𝒙 ^ 3 * (1 - 𝒚))
local notation "N" => (𝒙 - 𝒙 ^ 2 + 𝒙 ^ 3 * (1 - 𝒚))

private lemma bivariate : A * F = N := by
  have hF : (1 - 3 * 𝒙 + 𝒙 ^ 2) * F = 𝒙 * (1 - 𝒙) + 𝒙 * (𝒚 - 1) * G := by
    linear_combination (1 - 𝒙) * first_return_series + 𝒙 * M * pyramid_series +
      𝒙 * markedRight_series
  have hG : G = (2 * 𝒙 - 𝒙 ^ 2) * F - 𝒙 ^ 2 := by
    linear_combination uu_series + 𝒙 * M * pyramid_series - 𝒙 * first_return_series
  linear_combination hF + 𝒙 * (𝒚 - 1) * hG

local notation "Q" => (1 - 3 * 𝒛 + 𝒛 ^ 2)

private lemma totalGF : Q ^ 2 * T = 𝒛 ^ 3 := by
  -- Express the identity by shifts and marks to evaluate and differentiate at y = 1.
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) + 𝒙 * (𝒙 * (𝒙 * (1 - 𝒚 * 1))) +
      𝒙 * (F + F + F) - 𝒙 * (𝒙 * (F + F + F - (𝒚 * F + 𝒚 * F))) +
      𝒙 * (𝒙 * (𝒙 * (F - 𝒚 * F))) := by
    linear_combination bivariate
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [D, U, U] (by decide +kernel), map_one] at d
  linear_combination Q * d + (2 * 𝒛 ^ 2 - 𝒛 ^ 3) * e

private lemma closed (n : ℕ) : 10 * (nondecreasingDyckSubwordTotal [D, U, U] n : ℤ) =
    closedForm (-5) (-4) 3 0 n :=
  nondecreasingDyck_subword_UUU.closed [D, U, U] (-5) (-4) 3 0 _ totalGF
    (fun k => by simp [coeff_X_pow, show k + 4 ≠ 3 by omega])
    (fun k hk => by interval_cases k <;> decide +kernel) n

end nondecreasingDyck_subword_DUU

/-- **The subword $DUU$ in non-decreasing Dyck paths.** Let $F_{DUU}(x, y)$ and $D_{DUU}(x)$ be
the bivariate and univariate generating functions of the subword $DUU$ in non-decreasing Dyck
paths, let $d_{DUU}(n)$ be the total number of occurrences of $DUU$ over all non-decreasing Dyck
paths of semilength $n$, and let $F_n$ and $L_n$ denote the Fibonacci and Lucas numbers. Then
$$(1 - 3x + x^2(3 - 2y) - x^3(1 - y)) F_{DUU}(x, y) = x - x^2 + x^3(1 - y)$$
in $\mathbb{Z}[y][[x]]$,
$$(1 - 3x + x^2)^2 D_{DUU}(x) = x^3$$
in $\mathbb{Z}[[x]]$, and for every $n \ge 3$,
$$10 d_{DUU}(n) = -(5n + 4) F_{2n} + 3n L_{2n}.$$

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 7
(`jis-2025-25.1.6-thm-7`). -/
public theorem nondecreasingDyck_subword_DUU :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 * (3 - 2 * 𝒚) - 𝒙 ^ 3 * (1 - 𝒚))
        * nondecreasingDyckSubwordBivariateGF [D, U, U] = 𝒙 - 𝒙 ^ 2 + 𝒙 ^ 3 * (1 - 𝒚) ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [D, U, U] = 𝒛 ^ 3 ∧
    ∀ n : ℕ, 3 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [D, U, U] n : ℤ) =
        -(5 * (n : ℤ) + 4) * (Nat.fib (2 * n) : ℤ) + 3 * (n : ℤ) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_DUU.bivariate, nondecreasingDyck_subword_DUU.totalGF, fun n _ => by
    have h := nondecreasingDyck_subword_DUU.closed n
    unfold nondecreasingDyck_subword_UUU.closedForm at h
    linear_combination h⟩

namespace nondecreasingDyck_subword_UUUD

open PowerSeries
open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_empty
  enum_zero enum_right enum_good_zero emptyWeight rightWeight value slope slope_add slope_sub
  slope_X slope_Y slope_one slope_F total_rec)

private abbrev occurrences := dyckSubwordCount [U, U, U, D]

private lemma occurrences_up (l : List DyckStep) :
    occurrences (U :: l) = occurrences l + if [U, U, D] <+: l then 1 else 0 := by
  simp [occurrences, dyckSubwordCount, List.countP_cons]

private lemma occurrences_down (l : List DyckStep) : occurrences (D :: l) = occurrences l := rfl

-- An occurrence meeting the separating down step can only end there.
private lemma occurrences_append_down (l q : List DyckStep) :
    occurrences (l ++ D :: q) = occurrences (l ++ [D]) + occurrences q := by
  induction l with
  | nil =>
    simp only [List.nil_append, occurrences_down, show occurrences [] = 0 from rfl, zero_add]
  | cons s l ih =>
    cases s with
    | D => simpa only [List.cons_append, occurrences_down] using ih
    | U =>
      have h : [U, U, D] <+: l ++ D :: q ↔ [U, U, D] <+: l ++ [D] := by
        cases l with
        | nil => simp
        | cons a l =>
          cases l with
          | nil => simp
          | cons b l => cases l <;> simp [List.cons_prefix_cons]
      simp only [List.cons_append, occurrences_up, h, ih]
      omega

private lemma occurrences_snoc (p : DyckWord) :
    occurrences (p.toList ++ [D]) = occurrences p.toList := by
  by_cases hp : p.toList = []
  · rw [hp]; rfl
  · rw [← List.dropLast_append_getLast hp, p.getLast_eq_D hp]
    simpa only [List.append_assoc, List.singleton_append, occurrences_down,
      show occurrences [] = 0 from rfl, add_zero] using
      occurrences_append_down p.toList.dropLast [D]

-- The extra closing step supplies the innermost down step when the interior is empty.
-- Three pending ups suffice: any earlier up cannot begin a new UUUD.
private def countFrom (t : ℕ) (p : DyckWord) : ℕ :=
  occurrences (List.replicate t U ++ p.toList ++ [D])

private lemma countFrom_zero (p : DyckWord) : countFrom 0 p = occurrences p.toList :=
  occurrences_snoc p

private lemma countFrom_node (t : ℕ) (p q : DyckWord) :
    countFrom t (p.nest + q) = countFrom (t + 1) p + countFrom 0 q := by
  change occurrences (List.replicate t U ++ ((U :: (p.toList ++ [D])) ++ q.toList) ++ [D]) = _
  simpa only [countFrom, List.append_assoc, List.cons_append, List.singleton_append,
    List.replicate_zero, List.nil_append, List.replicate_succ'] using
    occurrences_append_down (List.replicate t U ++ U :: p.toList) (q.toList ++ [D])

private lemma countFrom_four (p : DyckWord) : countFrom 4 p = countFrom 3 p := by
  change occurrences (U :: U :: U :: U :: (p.toList ++ [D])) =
    occurrences (U :: U :: U :: (p.toList ++ [D]))
  rw [occurrences_up]
  rfl

private noncomputable def goodWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ countFrom t p else 0

private noncomputable def flatWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if valleys 0 p.toList = [] then Polynomial.X ^ countFrom t p else 0

private lemma goodWeight_node (t : ℕ) (p q : DyckWord) :
    goodWeight t (p.nest + q) = goodWeight (t + 1) p * emptyWeight q +
      flatWeight (t + 1) p * rightWeight [U, U, U, D] q := by
  simp only [goodWeight, good_node, countFrom_node, countFrom_zero, pow_add, emptyWeight,
    flatWeight, rightWeight]
  by_cases h : q = 0
  · subst q
    simp [show occurrences (0 : DyckWord).toList = 0 from rfl]
  · simp only [h, ite_false, mul_zero, zero_add]
    split_ifs <;> simp_all

private lemma flatWeight_node (t : ℕ) (p q : DyckWord) :
    flatWeight t (p.nest + q) = flatWeight (t + 1) p * emptyWeight q +
      (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
  simp only [flatWeight, flat_node, countFrom_node, emptyWeight, Pi.zero_apply, mul_zero, add_zero]
  by_cases h : q = 0
  · subst q
    simp [show countFrom 0 0 = 0 from rfl]
  · simp [h]

local notation "F" => nondecreasingDyckSubwordBivariateGF [U, U, U, D]
local notation "T" => nondecreasingDyckSubwordTotalGF [U, U, U, D]
local notation "G" => fun t => enumerator (goodWeight t)
local notation "P" => fun t => enumerator (flatWeight t)

private lemma countFrom_empty (t : ℕ) (ht : t ≤ 3) :
    countFrom t 0 = if 3 ≤ t then 1 else 0 := by
  interval_cases t <;> rfl

private lemma enum_good_rec (t : ℕ) (ht : t ≤ 3) :
    G t = (if 3 ≤ t then 𝒚 else 1) + 𝒙 * (G (t + 1) + P (t + 1) * F) := by
  dsimp only
  rw [enum_node _ _ _ _ _ (goodWeight_node t), enum_empty, enum_right, mul_one]
  simp only [goodWeight, show IsNondecreasingDyckPath 0 from by decide, ite_true,
    countFrom_empty t ht]
  split_ifs <;> simp

private lemma enum_flat_rec (t : ℕ) (ht : t ≤ 3) :
    P t = (if 3 ≤ t then 𝒚 else 1) + 𝒙 * P (t + 1) := by
  dsimp only
  rw [enum_node _ _ _ _ _ (flatWeight_node t), enum_empty, enum_zero, mul_one, mul_zero, add_zero]
  simp only [flatWeight, show valleys 0 (0 : DyckWord).toList = [] from rfl, ite_true,
    countFrom_empty t ht]
  split_ifs <;> simp

private lemma bivariate :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 + (3 - 3 * 𝒚) * 𝒙 ^ 3 - 2 * (1 - 𝒚) * 𝒙 ^ 4) * F =
      (1 - 𝒙) * (𝒙 + 𝒙 ^ 3 * (𝒚 - 1)) := by
  have hzero : G 0 = 1 + F := by
    change enumerator (fun p => if IsNondecreasingDyckPath p then
      Polynomial.X ^ countFrom 0 p else 0) = _
    simp only [countFrom_zero]
    exact enum_good_zero [U, U, U, D] rfl
  have hG : G 4 = G 3 := congrArg enumerator (funext fun p => by
    simp only [goodWeight, countFrom_four])
  have hP : P 4 = P 3 := congrArg enumerator (funext fun p => by
    simp only [flatWeight, countFrom_four])
  have g₀ : 1 + F = 1 + 𝒙 * (G 1 + P 1 * F) := by
    simpa only [hzero, ite_eq_right (show ¬ 3 ≤ 0 by decide)] using enum_good_rec 0 (by decide)
  have g₁ : G 1 = 1 + 𝒙 * (G 2 + P 2 * F) := by
    simpa only [ite_eq_right (show ¬ 3 ≤ 1 by decide)] using enum_good_rec 1 (by decide)
  have g₂ : G 2 = 1 + 𝒙 * (G 3 + P 3 * F) := by
    simpa only [ite_eq_right (show ¬ 3 ≤ 2 by decide)] using enum_good_rec 2 (by decide)
  have g₃ : G 3 = 𝒚 + 𝒙 * (G 3 + P 3 * F) := by
    simpa only [ite_eq_left (le_refl 3), hG, hP] using enum_good_rec 3 (by decide)
  have p₁ : P 1 = 1 + 𝒙 * P 2 := by
    simpa only [ite_eq_right (show ¬ 3 ≤ 1 by decide)] using enum_flat_rec 1 (by decide)
  have p₂ : P 2 = 1 + 𝒙 * P 3 := by
    simpa only [ite_eq_right (show ¬ 3 ≤ 2 by decide)] using enum_flat_rec 2 (by decide)
  have p₃ : (1 - 𝒙) * P 3 = 𝒚 := by
    have h : P 3 = 𝒚 + 𝒙 * P 3 := by
      simpa only [ite_eq_left (le_refl 3), hP] using enum_flat_rec 3 (by decide)
    linear_combination h
  have h : F = 𝒙 + 𝒙 ^ 2 * (G 3 + 1 - 𝒚) +
      (𝒙 + 2 * 𝒙 ^ 2 + 2 * 𝒙 ^ 3 * P 3) * F := by
    linear_combination g₀ + 𝒙 * g₁ + 𝒙 ^ 2 * g₂ - 𝒙 ^ 2 * g₃ +
      𝒙 * F * p₁ + 2 * 𝒙 ^ 2 * F * p₂
  linear_combination (1 - 𝒙) ^ 2 * h + (1 - 𝒙) * 𝒙 ^ 2 * g₃ +
    (2 * 𝒙 ^ 3 * (1 - 𝒙) * F + 𝒙 ^ 3 * F) * p₃

private lemma totalGF : (1 + 𝒛 * (𝒛 - 3)) ^ 2 * T = (𝒛 - 1) ^ 2 * 𝒛 ^ 3 * (𝒛 + 1) := by
  let M := 𝒚 * F - F
  let N := 𝒚 * (1 : PowerSeries (Polynomial ℤ)) - 1
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) + 𝒙 * (𝒙 * (𝒙 * (N - 𝒙 * N))) +
      𝒙 * (F + F + F) - 𝒙 * (𝒙 * F) + 𝒙 * (𝒙 * (𝒙 * (M + M + M))) -
      𝒙 * (𝒙 * (𝒙 * (𝒙 * (M + M)))) := by
    dsimp only [M, N]
    linear_combination bivariate
  dsimp only [M, N] at h
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [U, U, U, D] (by decide +kernel), map_one] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + (3 * 𝒛 ^ 3 - 2 * 𝒛 ^ 4) * e

-- The squared quadratic denominator gives the same recurrence as the
-- affine-weighted Fibonacci and Lucas subsequences, starting at semilength three.
private def formula (k : ℕ) : ℤ :=
  ((k : ℤ) + 3) * (Nat.fib (2 * k + 1) : ℤ) - (lucasNumber (2 * k) : ℤ)

private lemma formula_rec (k : ℕ) : formula (k + 4) =
    6 * formula (k + 3) - 11 * formula (k + 2) + 6 * formula (k + 1) - formula k := by
  have hf (j : ℕ) : (Nat.fib (j + 2) : ℤ) = Nat.fib j + (Nat.fib (j + 1) : ℤ) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  have hl (j : ℕ) : (lucasNumber (j + 2) : ℤ) = lucasNumber (j + 1) + (lucasNumber j : ℤ) := by
    rw [lucasNumber, Nat.cast_add]
  simp only [formula, Nat.mul_add, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd,
    Nat.cast_add, Nat.cast_ofNat]
  generalize 2 * k = j
  rw [hf (j + 7), hf (j + 6), hf (j + 5), hf (j + 4), hf (j + 3), hf (j + 2), hf (j + 1),
    hl (j + 6), hl (j + 5), hl (j + 4), hl (j + 3), hl (j + 2), hl (j + 1), hl j]
  ring

private lemma total_formula (k : ℕ) :
    (nondecreasingDyckSubwordTotal [U, U, U, D] (k + 3) : ℤ) = formula k := by
  have hgf : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * T = 𝒛 ^ 3 - 𝒛 ^ 4 - 𝒛 ^ 5 + 𝒛 ^ 6 := by
    linear_combination totalGF
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 => decide +kernel
    | k + 4 =>
      have hz : coeff (k + 3 + 4) (𝒛 ^ 3 - 𝒛 ^ 4 - 𝒛 ^ 5 + 𝒛 ^ 6) = 0 := by
        simp [coeff_X_pow, show k + 3 + 4 ≠ 3 by omega, show k + 3 + 4 ≠ 5 by omega,
          show k + 3 + 4 ≠ 6 by omega]
      have h := total_rec [U, U, U, D] _ hgf (k + 3) hz
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have h₂ := ih (k + 2) (by omega)
      have h₃ := ih (k + 3) (by omega)
      linear_combination h + 6 * h₃ - 11 * h₂ + 6 * h₁ - h₀ - formula_rec k

private lemma closed (n : ℕ) (hn : 3 ≤ n) :
    (nondecreasingDyckSubwordTotal [U, U, U, D] n : ℤ) =
      (n : ℤ) * (Nat.fib (2 * n - 5) : ℤ) - (lucasNumber (2 * n - 6) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simpa only [formula, Nat.cast_add, Nat.cast_ofNat, show 2 * (k + 3) - 5 = 2 * k + 1 by omega,
    show 2 * (k + 3) - 6 = 2 * k by omega] using total_formula k

end nondecreasingDyck_subword_UUUD

/-- **Subword $UUUD$ in non-decreasing Dyck paths.** Let $F_{UUUD}(x, y) \in \mathbb{Z}[y][[x]]$ be
the bivariate generating function with constant term $0$ in which, for $n \ge 1$, the coefficient
of $x^n$ is the sum of $y^{k(P)}$ over the non-decreasing Dyck paths $P$ of semilength $n$, where
$k(P)$ is the number of occurrences of the subword $UUUD$ in $P$. Let $d_{UUUD}(n)$ be the total
number of occurrences of $UUUD$ over all non-decreasing Dyck paths of semilength $n$, let
$D_{UUUD}(x) = \sum_{n \ge 0} d_{UUUD}(n) x^n \in \mathbb{Z}[[x]]$, and let $F_n$ and $L_n$ denote
the Fibonacci and Lucas numbers. Then
$(1 - 3x + x^2 + (3 - 3y) x^3 - 2(1 - y) x^4) F_{UUUD}(x, y) = (1 - x)(x + x^3 (y - 1))$,
$(1 + x(x - 3))^2 D_{UUUD}(x) = (x - 1)^2 x^3 (x + 1)$, and for every $n \ge 3$,
$d_{UUUD}(n) = n F_{2n-5} - L_{2n-6}$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 12
(`jis-2025-25.1.6-thm-12`). -/
public theorem nondecreasingDyck_subword_UUUD :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 + (3 - 3 * 𝒚) * 𝒙 ^ 3 - 2 * (1 - 𝒚) * 𝒙 ^ 4)
        * nondecreasingDyckSubwordBivariateGF [U, U, U, D] = (1 - 𝒙) * (𝒙 + 𝒙 ^ 3 * (𝒚 - 1)) ∧
    ((1 + 𝒛 * (𝒛 - 3)) ^ 2) * nondecreasingDyckSubwordTotalGF [U, U, U, D]
        = (𝒛 - 1) ^ 2 * 𝒛 ^ 3 * (𝒛 + 1) ∧
    ∀ n : ℕ, 3 ≤ n →
      (nondecreasingDyckSubwordTotal [U, U, U, D] n : ℤ) =
        (n : ℤ) * (Nat.fib (2 * n - 5) : ℤ) - (lucasNumber (2 * n - 6) : ℤ) :=
  ⟨nondecreasingDyck_subword_UUUD.bivariate, nondecreasingDyck_subword_UUUD.totalGF,
    nondecreasingDyck_subword_UUUD.closed⟩

namespace nondecreasingDyck_subword_UUD

open PowerSeries
open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_empty
  enum_zero enum_right enum_good_zero emptyWeight rightWeight value slope slope_add slope_sub
  slope_X slope_Y slope_one slope_F)

private abbrev occurrences := dyckSubwordCount [U, U, D]

private lemma occurrences_up (l : List DyckStep) :
    occurrences (U :: l) = occurrences l + if [U, D] <+: l then 1 else 0 := by
  simp [occurrences, dyckSubwordCount, List.countP_cons]

private lemma occurrences_down (l : List DyckStep) : occurrences (D :: l) = occurrences l := rfl

-- The separating down step can end a mark but cannot lie inside one.
private lemma occurrences_append_down (l q : List DyckStep) :
    occurrences (l ++ D :: q) = occurrences (l ++ [D]) + occurrences q := by
  induction l with
  | nil =>
    simp only [List.nil_append, occurrences_down, show occurrences [] = 0 from rfl, zero_add]
  | cons s l ih =>
    cases s with
    | D => simpa only [List.cons_append, occurrences_down] using ih
    | U =>
      have h : [U, D] <+: l ++ D :: q ↔ [U, D] <+: l ++ [D] := by
        cases l with
        | nil => simp
        | cons a l => cases l <;> simp [List.cons_prefix_cons]
      simp only [List.cons_append, occurrences_up, h, ih]
      omega

private lemma occurrences_snoc (p : DyckWord) :
    occurrences (p.toList ++ [D]) = occurrences p.toList := by
  by_cases hp : p.toList = []
  · rw [hp]; rfl
  · rw [← List.dropLast_append_getLast hp, p.getLast_eq_D hp]
    simpa only [List.append_assoc, List.singleton_append, occurrences_down,
      show occurrences [] = 0 from rfl, add_zero] using
      occurrences_append_down p.toList.dropLast [D]

-- Two pending up steps suffice. Include the closing down step so an empty
-- interior still records an occurrence at the end of an ascent of length two.
private def countFrom (t : ℕ) (p : DyckWord) : ℕ :=
  occurrences (List.replicate t U ++ p.toList ++ [D])

private lemma countFrom_zero (p : DyckWord) : countFrom 0 p = occurrences p.toList :=
  occurrences_snoc p

private lemma countFrom_node (t : ℕ) (p q : DyckWord) :
    countFrom t (p.nest + q) = countFrom (t + 1) p + countFrom 0 q := by
  change occurrences (List.replicate t U ++ ((U :: (p.toList ++ [D])) ++ q.toList) ++ [D]) = _
  simpa only [countFrom, List.append_assoc, List.cons_append, List.singleton_append,
    List.replicate_zero, List.nil_append, List.replicate_succ'] using
    occurrences_append_down (List.replicate t U ++ U :: p.toList) (q.toList ++ [D])

private lemma countFrom_three (p : DyckWord) : countFrom 3 p = countFrom 2 p := by
  change occurrences (U :: U :: U :: (p.toList ++ [D])) =
    occurrences (U :: U :: (p.toList ++ [D]))
  rw [occurrences_up]
  rfl

private noncomputable def goodWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ countFrom t p else 0

private noncomputable def flatWeight (t : ℕ) (p : DyckWord) : Polynomial ℤ :=
  if valleys 0 p.toList = [] then Polynomial.X ^ countFrom t p else 0

private lemma goodWeight_node (t : ℕ) (p q : DyckWord) :
    goodWeight t (p.nest + q) = goodWeight (t + 1) p * emptyWeight q +
      flatWeight (t + 1) p * rightWeight [U, U, D] q := by
  simp only [goodWeight, good_node, countFrom_node, countFrom_zero, pow_add, emptyWeight,
    flatWeight, rightWeight]
  by_cases h : q = 0
  · subst q
    simp [show occurrences (0 : DyckWord).toList = 0 from rfl]
  · simp only [h, ite_false, mul_zero, zero_add]
    split_ifs <;> simp_all

private lemma flatWeight_node (t : ℕ) (p q : DyckWord) :
    flatWeight t (p.nest + q) = flatWeight (t + 1) p * emptyWeight q +
      (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
  simp only [flatWeight, flat_node, countFrom_node, emptyWeight, Pi.zero_apply, mul_zero, add_zero]
  by_cases h : q = 0
  · subst q
    simp [show countFrom 0 0 = 0 from rfl]
  · simp [h]

local notation "F" => nondecreasingDyckSubwordBivariateGF [U, U, D]
local notation "T" => nondecreasingDyckSubwordTotalGF [U, U, D]
local notation "G" => fun t => enumerator (goodWeight t)
local notation "P" => fun t => enumerator (flatWeight t)

private lemma countFrom_empty (t : ℕ) (ht : t ≤ 2) :
    countFrom t 0 = if 2 ≤ t then 1 else 0 := by
  interval_cases t <;> rfl

private lemma enum_good_rec (t : ℕ) (ht : t ≤ 2) :
    G t = (if 2 ≤ t then 𝒚 else 1) + 𝒙 * (G (t + 1) + P (t + 1) * F) := by
  dsimp only
  rw [enum_node _ _ _ _ _ (goodWeight_node t), enum_empty, enum_right, mul_one]
  simp only [goodWeight, show IsNondecreasingDyckPath 0 from by decide, ite_true,
    countFrom_empty t ht]
  split_ifs <;> simp

private lemma enum_flat_rec (t : ℕ) (ht : t ≤ 2) :
    P t = (if 2 ≤ t then 𝒚 else 1) + 𝒙 * P (t + 1) := by
  dsimp only
  rw [enum_node _ _ _ _ _ (flatWeight_node t), enum_empty, enum_zero, mul_one, mul_zero, add_zero]
  simp only [flatWeight, show valleys 0 (0 : DyckWord).toList = [] from rfl,
    countFrom_empty t ht]
  split_ifs <;> simp

private lemma bivariate :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 * (3 - 2 * 𝒚) - 𝒙 ^ 3 * (1 - 𝒚)) * F =
      (1 - 𝒙) * 𝒙 * (1 - 𝒙 * (1 - 𝒚)) := by
  have hzero : G 0 = 1 + F := by
    change enumerator (fun p => if IsNondecreasingDyckPath p then
      Polynomial.X ^ countFrom 0 p else 0) = _
    simp only [countFrom_zero]
    exact enum_good_zero [U, U, D] rfl
  have hG : G 3 = G 2 := congrArg enumerator (funext fun p => by
    simp only [goodWeight, countFrom_three])
  have hP : P 3 = P 2 := congrArg enumerator (funext fun p => by
    simp only [flatWeight, countFrom_three])
  have g₀ : 1 + F = 1 + 𝒙 * (G 1 + P 1 * F) := by
    simpa only [hzero, ite_eq_right (show ¬ 2 ≤ 0 by decide)] using enum_good_rec 0 (by decide)
  have g₁ : G 1 = 1 + 𝒙 * (G 2 + P 2 * F) := by
    simpa only [ite_eq_right (show ¬ 2 ≤ 1 by decide)] using enum_good_rec 1 (by decide)
  have g₂ : G 2 = 𝒚 + 𝒙 * (G 2 + P 2 * F) := by
    simpa only [ite_eq_left (le_refl 2), hG, hP] using enum_good_rec 2 (by decide)
  have p₁ : P 1 = 1 + 𝒙 * P 2 := by
    simpa only [ite_eq_right (show ¬ 2 ≤ 1 by decide)] using enum_flat_rec 1 (by decide)
  have p₂ : (1 - 𝒙) * P 2 = 𝒚 := by
    have h : P 2 = 𝒚 + 𝒙 * P 2 := by
      simpa only [ite_eq_left (le_refl 2), hP] using enum_flat_rec 2 (by decide)
    linear_combination h
  have h : F = 𝒙 * G 2 + 𝒙 * (1 - 𝒚) + 𝒙 * F + 𝒙 ^ 2 * P 2 * F := by
    linear_combination g₀ + 𝒙 * g₁ - 𝒙 * g₂ + 𝒙 * F * p₁
  linear_combination (1 - 𝒙) ^ 2 * h + 𝒙 * (1 - 𝒙) * g₂ +
    (𝒙 ^ 2 * F + 𝒙 ^ 2 * (1 - 𝒙) * F) * p₂

private lemma totalGF : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * T = (1 - 𝒛) ^ 2 * 𝒛 ^ 2 := by
  let M := 𝒚 * F - F
  let N := 𝒚 * (1 : PowerSeries (Polynomial ℤ)) - 1
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) + 𝒙 * (𝒙 * N) - 𝒙 * (𝒙 * (𝒙 * N)) +
      𝒙 * (F + F + F) - 𝒙 * (𝒙 * F) + 𝒙 * (𝒙 * (M + M)) - 𝒙 * (𝒙 * (𝒙 * M)) := by
    dsimp only [M, N]
    linear_combination bivariate
  dsimp only [M, N] at h
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [U, U, D] (by decide +kernel), map_one] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + (2 * 𝒛 ^ 2 - 𝒛 ^ 3) * e

-- Theorem 5 gives the same total series for UDU, so its closed form applies.
private lemma closed (n : ℕ) (hn : 3 ≤ n) :
    10 * (nondecreasingDyckSubwordTotal [U, U, D] n : ℤ) =
      (-5 * (n : ℤ) + 11) * (Nat.fib (2 * n) : ℤ) +
        (3 * (n : ℤ) - 5) * (lucasNumber (2 * n) : ℤ) := by
  have hden : ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    simp at hc
  have hseries : T = nondecreasingDyckSubwordTotalGF [U, D, U] := by
    apply mul_left_cancel₀ hden
    rw [totalGF, nondecreasingDyck_subword_UDU.2.1, mul_comm]
  have hcount : (nondecreasingDyckSubwordTotal [U, U, D] n : ℤ) =
      nondecreasingDyckSubwordTotal [U, D, U] n := by
    simpa [nondecreasingDyckSubwordTotalGF] using congrArg (PowerSeries.coeff n) hseries
  rw [hcount]
  exact nondecreasingDyck_subword_UDU.2.2 n (by omega)

end nondecreasingDyck_subword_UUD

/-- **Generating functions and closed form for the subword $UUD$ in non-decreasing Dyck paths.**
For $n \ge 0$ let $\mathcal{D}_n$ be the set of non-decreasing Dyck paths of semilength $n$, let
$\#_{UUD}(P)$ be the number of occurrences of the subword $UUD$ in a path $P$, and let
$d_{UUD}(n) = \sum_{P \in \mathcal{D}_n} \#_{UUD}(P)$. Let
$F_{UUD}(x, y) = \sum_{n \ge 1} \sum_{P \in \mathcal{D}_n} y^{\#_{UUD}(P)} x^n$, a power series
in $x$ with coefficients in $\mathbb{Z}[y]$, and $D_{UUD}(x) = \sum_{n \ge 0} d_{UUD}(n) x^n$ in
$\mathbb{Z}[[x]]$. Then
$$(1 - 3x + x^2 (3 - 2y) - x^3 (1 - y)) F_{UUD}(x, y) = (1 - x) x (1 - x(1 - y))$$
and $(1 - 3x + x^2)^2 D_{UUD}(x) = (1 - x)^2 x^2$, and for every $n \ge 3$,
$$10\, d_{UUD}(n) = (11 - 5n) F_{2n} + (3n - 5) L_{2n},$$
where $F_k$ and $L_k$ are the Fibonacci and Lucas numbers ($F_0 = 0$, $F_1 = 1$, $L_0 = 2$,
$L_1 = 1$).

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 11
(`jis-2025-25.1.6-thm-11`). -/
public theorem nondecreasingDyck_subword_UUD :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 * (3 - 2 * 𝒚) - 𝒙 ^ 3 * (1 - 𝒚))
        * nondecreasingDyckSubwordBivariateGF [U, U, D] = (1 - 𝒙) * 𝒙 * (1 - 𝒙 * (1 - 𝒚)) ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [U, U, D] = (1 - 𝒛) ^ 2 * 𝒛 ^ 2 ∧
    ∀ n : ℕ, 3 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [U, U, D] n : ℤ) =
        (-5 * (n : ℤ) + 11) * (Nat.fib (2 * n) : ℤ) +
          (3 * (n : ℤ) - 5) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_UUD.bivariate, nondecreasingDyck_subword_UUD.totalGF,
    nondecreasingDyck_subword_UUD.closed⟩

namespace nondecreasingDyck_subword_UDD

open PowerSeries
open nondecreasingDyck_subword_UUU (valleys good_node enumerator enum_node enum_empty
  emptyWeight enum_mark value slope slope_add slope_sub slope_one slope_F total closedForm
  closedForm_rec)
open nondecreasingDyck_subword_DU (pyramidWeight pyramid_series)
open nondecreasingDyck_subword_U_pow (slope_mul value_X)
open nondecreasingDyck_subword_U_D_pow (downCount downCount_nest downCount_node split_last_peak
  lastPeak_end pyramid pyramid_length eq_pyramid downCount_pyramid mark goodWrap flatWrap)

private abbrev endsPeak (p : DyckWord) : Prop := dyckLastPeakHeight p.toList = some 1

-- The last descent is a single down step precisely when the last peak has height one.
private lemma endsPeak_node (p q : DyckWord) :
    endsPeak (p.nest + q) ↔ if q = 0 then p = 0 else endsPeak q := by
  by_cases hq : q = 0
  · subst q
    simp only [add_zero]
    by_cases hp : p = 0
    · subst p
      decide
    · obtain ⟨a, k, h⟩ := split_last_peak p hp
      have hn : p.nest.toList = (U :: a) ++ U :: List.replicate ((k + 1) + 1) D := by
        change U :: (p.toList ++ [D]) = _
        rw [h, List.replicate_succ' (n := k + 1) (a := D)]
        simp only [List.append_assoc, List.cons_append]
      simp [endsPeak, hp, lastPeak_end _ _ _ hn]
  · obtain ⟨a, k, h⟩ := split_last_peak q hq
    have hn : (p.nest + q).toList = (p.nest.toList ++ a) ++ U :: List.replicate (k + 1) D := by
      change p.nest.toList ++ q.toList = _
      rw [h, List.append_assoc]
    simp [endsPeak, hq, lastPeak_end _ _ _ hn, lastPeak_end _ _ _ h]

private noncomputable def endWeight (p : DyckWord) : Polynomial ℤ :=
  if endsPeak p then mark IsNondecreasingDyckPath (fun q => downCount 1 q.toList) p else 0

local notation "F" => nondecreasingDyckSubwordBivariateGF [U, D, D]
local notation "G" => enumerator endWeight
local notation "P" => flatWrap 1
local notation "T" => nondecreasingDyckSubwordTotalGF [U, D, D]

private lemma endWeight_node (p q : DyckWord) :
    endWeight (p.nest + q) = emptyWeight p * emptyWeight q +
      mark (fun r => valleys 0 r.toList = []) (fun r => downCount 1 r.nest.toList) p *
        endWeight q := by
  rw [endWeight, if_congr (endsPeak_node p q) rfl rfl]
  by_cases hq : q = 0
  · subst q
    by_cases hp : p = 0
    · subst p
      simp [mark, emptyWeight, show endWeight 0 = 0 from rfl,
        show IsNondecreasingDyckPath (0 : DyckWord).nest by decide,
        show downCount 1 (0 : DyckWord).nest.toList = 0 from rfl]
    · simp [hp, endWeight, endsPeak, dyckLastPeakHeight, emptyWeight,
        show (0 : DyckWord).toList = [] from rfl]
  · simp only [hq, ite_false, emptyWeight, mul_zero, zero_add, endWeight, mark, good_node,
      downCount_node, pow_add]
    split_ifs <;> simp_all

private lemma end_series : G = 𝒙 * (1 + P * G) := by
  have h := enum_node _ _ _ _ _ endWeight_node
  simpa only [enum_empty, mul_one, show endWeight 0 = 0 from rfl, map_zero, zero_add, flatWrap]
    using h

private lemma wrap_series : goodWrap 1 = 1 + F - G + 𝒚 * G := by
  have hmark := enum_mark (fun p => Polynomial.X * endWeight p) endWeight (fun _ => rfl)
  have hgood : enumerator (mark IsNondecreasingDyckPath (fun p => downCount 1 p.toList)) = 1 + F :=
    nondecreasingDyck_subword_UUU.enum_good_zero [U, D, D] rfl
  rw [← hgood, ← hmark]
  ext1 n
  simp only [map_add, map_sub, goodWrap, enumerator, coeff_mk, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  generalize DyckWord.ofTree t = p
  simp only [mark, downCount_nest, Nat.one_ne_zero, and_false, ite_false, add_zero, endWeight,
    endsPeak]
  by_cases hp : IsNondecreasingDyckPath p <;> by_cases he : dyckLastPeakHeight p.toList = some 1 <;>
    simp [hp, he, pow_succ, mul_comm]

private lemma pyramid_mark (p : DyckWord) :
    mark (fun r => valleys 0 r.toList = []) (fun r => downCount 1 r.nest.toList) p =
      emptyWeight p + Polynomial.X * (pyramidWeight p - emptyWeight p) := by
  by_cases h : valleys 0 p.toList = []
  · by_cases hp : p = 0
    · subst p
      simp [mark, emptyWeight, pyramidWeight, show valleys 0 (0 : DyckWord).toList = [] from rfl,
        show downCount 1 (0 : DyckWord).nest.toList = 0 from rfl]
    · have hs : 0 < p.semilength := by
        by_contra! hn
        have he := eq_pyramid p h
        rw [show p.semilength = 0 by omega] at he
        exact hp he
      have hc : downCount 1 p.nest.toList = 1 := by
        conv_lhs => rw [eq_pyramid p h]
        change downCount 1 (pyramid (p.semilength + 1)).toList = 1
        rw [downCount_pyramid]
        split_ifs <;> omega
      simp [h, hp, hc, mark, emptyWeight, pyramidWeight]
  · have hp : p ≠ 0 := fun hp => h (by subst p; rfl)
    simp [mark, emptyWeight, pyramidWeight, h, hp]

private lemma pyramid_mark_series : (1 - 𝒙) * P = 1 - 𝒙 * (1 - 𝒚) := by
  let S := enumerator pyramidWeight
  have hs : enumerator (fun p => pyramidWeight p - emptyWeight p) = S - 1 := by
    rw [← enum_empty]
    ext1 n
    simp [S, enumerator, Finset.sum_sub_distrib]
  have he : P = 1 + 𝒚 * (S - 1) := by
    rw [← hs, ← enum_empty,
      ← enum_mark (fun p => Polynomial.X * (pyramidWeight p - emptyWeight p)) _ (fun _ => rfl)]
    ext1 n
    simp [flatWrap, enumerator, pyramid_mark, Finset.sum_add_distrib]
  linear_combination (1 - 𝒙) * he + 𝒚 * pyramid_series

local notation "A" => (1 - 3 * 𝒙 + 𝒙 ^ 2 * (2 - 𝒚))
local notation "B" => (1 - 2 * 𝒙 + 𝒙 ^ 2 * (1 - 𝒚))
local notation "R" => ((1 - 𝒙) * (1 - 2 * 𝒙) * (1 - 𝒙 * (1 - 𝒚)) * 𝒙)

private lemma bivariate : A * B * F = R := by
  have h : 1 + F = 1 + 𝒙 * (goodWrap 1 + P * F) :=
    nondecreasingDyck_subword_U_D_pow.first_return_series 1
  have ha : (1 - 𝒙) * (1 - 𝒙 - 𝒙 * P) = A := by
    linear_combination -𝒙 * pyramid_mark_series
  have hb : (1 - 𝒙) * (1 - 𝒙 * P) = B := by
    linear_combination -𝒙 * pyramid_mark_series
  have hF : A * F = (1 - 𝒙) * 𝒙 + (1 - 𝒙) * 𝒙 * (𝒚 - 1) * G := by
    linear_combination (1 - 𝒙) * h + (1 - 𝒙) * 𝒙 * wrap_series - F * ha
  have hG : B * G = (1 - 𝒙) * 𝒙 := by
    linear_combination (1 - 𝒙) * end_series - G * hb
  linear_combination B * hF + (1 - 𝒙) * 𝒙 * (𝒚 - 1) * hG

local notation "Q" => (1 - 3 * 𝒛 + 𝒛 ^ 2)
local notation "L" => (1 - 2 * 𝒛)
local notation "N" => ((1 - 𝒛) * (1 - 3 * 𝒛 + 2 * 𝒛 ^ 2 - 𝒛 ^ 3) * 𝒛 ^ 2)

private lemma totalGF : L * Q ^ 2 * T = N := by
  have vy : value 𝒚 = 1 := by simp [value, PowerSeries.map_C]
  have dx : slope 𝒙 = 0 := nondecreasingDyck_subword_DDD.slope_x
  have dy : slope 𝒚 = 1 := nondecreasingDyck_subword_DDD.slope_y
  have va : value A = Q := by
    simp only [map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, value_X, vy]
    ring
  have vb : value B = L := by
    simp only [map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, value_X, vy]
    ring
  have vr : value R = L * ((1 - 𝒛) * 𝒛) := by
    simp only [map_sub, map_mul, map_one, map_ofNat, value_X, vy]
    ring
  have hL : L ≠ 0 := by
    intro h
    have e := congrArg PowerSeries.constantCoeff h
    simp at e
  have e : Q * value F = (1 - 𝒛) * 𝒛 := by
    apply mul_left_cancel₀ hL
    have hv := congrArg value bivariate
    rw [map_mul, map_mul, va, vb, vr] at hv
    linear_combination hv
  have two : (2 : PowerSeries (Polynomial ℤ)) = 1 + 1 := by ring
  have three : (3 : PowerSeries (Polynomial ℤ)) = 1 + 1 + 1 := by ring
  have da : slope A = -𝒛 ^ 2 := by
    simp only [two, three, pow_two, slope_sub, slope_add, slope_mul, slope_one, dx, dy,
      map_one, map_add, map_sub, map_mul, value_X, vy]
    ring
  have db : slope B = -𝒛 ^ 2 := by
    simp only [two, pow_two, slope_sub, slope_add, slope_mul, slope_one, dx, dy,
      map_one, map_add, map_sub, map_mul, value_X, vy]
    ring
  have dr : slope R = (1 - 𝒛) * L * 𝒛 ^ 2 := by
    simp only [two, pow_two, slope_sub, slope_add, slope_mul, slope_one, dx, dy,
      map_one, map_add, map_sub, map_mul, value_X, vy]
    ring
  have h := congrArg slope bivariate
  rw [slope_mul (A * B) F, slope_mul A B, map_mul, va, vb, da, db, dr,
    slope_F [U, D, D] (by decide +kernel)] at h
  linear_combination Q * h + 𝒛 ^ 2 * (Q + L) * e

-- Beyond the numerator's degree the coefficients obey the recurrence of `(1 - 2x)Q²`.
private lemma total_rec (n : ℕ) : total [U, D, D] (n + 7) =
    8 * total [U, D, D] (n + 6) - 23 * total [U, D, D] (n + 5) +
      28 * total [U, D, D] (n + 4) - 13 * total [U, D, D] (n + 3) +
      2 * total [U, D, D] (n + 2) := by
  have h : T - 𝒛 * (8 * T) + 𝒛 * (𝒛 * (23 * T)) - 𝒛 * (𝒛 * (𝒛 * (28 * T))) +
      𝒛 * (𝒛 * (𝒛 * (𝒛 * (13 * T)))) - 𝒛 * (𝒛 * (𝒛 * (𝒛 * (𝒛 * (2 * T))))) =
      𝒛 ^ 2 - 4 * 𝒛 ^ 3 + 5 * 𝒛 ^ 4 - 3 * 𝒛 ^ 5 + 𝒛 ^ 6 := by
    linear_combination totalGF
  have e := congrArg (coeff (n + 7)) h
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_ofNat_mul, coeff_X_pow,
    show n + 7 ≠ 2 by omega, show n + 7 ≠ 3 by omega, show n + 7 ≠ 4 by omega,
    show n + 7 ≠ 5 by omega, show n + 7 ≠ 6 by omega, ite_false, mul_zero, add_zero, sub_zero,
    nondecreasingDyckSubwordTotalGF, coeff_mk] at e
  linear_combination e

private def candidate (n : ℕ) : ℤ := closedForm 5 (-9) (-2) 5 (n + 2) - 5 * 2 ^ n

private lemma candidate_rec (n : ℕ) : candidate (n + 5) = 8 * candidate (n + 4) -
    23 * candidate (n + 3) + 28 * candidate (n + 2) - 13 * candidate (n + 1) + 2 * candidate n := by
  have h₀ := closedForm_rec 5 (-9) (-2) 5 (n + 2)
  have h₁ := closedForm_rec 5 (-9) (-2) 5 (n + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₀ h₁
  simp only [candidate, Nat.add_assoc, Nat.reduceAdd, pow_succ]
  linear_combination h₁ - 2 * h₀

set_option maxRecDepth 4096 in
private lemma initial (n : ℕ) (hn : n < 5) : 5 * total [U, D, D] (n + 2) = candidate n := by
  interval_cases n <;> decide +kernel

private lemma closed (n : ℕ) : 5 * total [U, D, D] (n + 2) = candidate n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 5
    · exact initial n h
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [show k + 5 + 2 = k + 7 by omega, total_rec, candidate_rec]
      linear_combination 8 * ih (k + 4) (by omega) - 23 * ih (k + 3) (by omega) +
        28 * ih (k + 2) (by omega) - 13 * ih (k + 1) (by omega) + 2 * ih k (by omega)

end nondecreasingDyck_subword_UDD

/-- **Generating functions and closed form for the subword $UDD$ in non-decreasing Dyck paths.**
For $n \ge 0$ let $\mathcal{D}_n$ be the set of non-decreasing Dyck paths of semilength $n$, let
$\#_{UDD}(P)$ be the number of occurrences of the subword $UDD$ in a path $P$, and let
$d_{UDD}(n) = \sum_{P \in \mathcal{D}_n} \#_{UDD}(P)$. Let
$F_{UDD}(x, y) = \sum_{n \ge 1} \sum_{P \in \mathcal{D}_n} y^{\#_{UDD}(P)} x^n$, a power series
in $x$ with coefficients in $\mathbb{Z}[y]$, and $D_{UDD}(x) = \sum_{n \ge 0} d_{UDD}(n) x^n$ in
$\mathbb{Z}[[x]]$. Then
$$(1 - 3x + x^2 (2 - y)) (1 - 2x + x^2 (1 - y)) F_{UDD}(x, y) = (1 - x)(1 - 2x)(1 - x(1 - y)) x$$
and
$$(1 - 2x)(1 - 3x + x^2)^2 D_{UDD}(x) = (1 - x)(1 - 3x + 2x^2 - x^3) x^2,$$
and for every $n \ge 2$,
$$5\, d_{UDD}(n) = (5n - 9) F_{2n} + (5 - 2n) L_{2n} - 5 \cdot 2^{n-2},$$
where $F_k$ and $L_k$ are the Fibonacci and Lucas numbers ($F_0 = 0$, $F_1 = 1$, $L_0 = 2$,
$L_1 = 1$).

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 6
(`jis-2025-25.1.6-thm-6`). -/
public theorem nondecreasingDyck_subword_UDD :
    ((1 - 3 * 𝒙 + 𝒙 ^ 2 * (2 - 𝒚)) * (1 - 2 * 𝒙 + 𝒙 ^ 2 * (1 - 𝒚)))
        * nondecreasingDyckSubwordBivariateGF [U, D, D]
        = (1 - 𝒙) * (1 - 2 * 𝒙) * (1 - 𝒙 * (1 - 𝒚)) * 𝒙 ∧
    ((1 - 2 * 𝒛) * (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [U, D, D]
        = (1 - 𝒛) * (1 - 3 * 𝒛 + 2 * 𝒛 ^ 2 - 𝒛 ^ 3) * 𝒛 ^ 2 ∧
    ∀ n : ℕ, 2 ≤ n →
      5 * (nondecreasingDyckSubwordTotal [U, D, D] n : ℤ) =
        (5 * (n : ℤ) - 9) * (Nat.fib (2 * n) : ℤ) + (-2 * (n : ℤ) + 5) * (lucasNumber (2 * n) : ℤ)
            - 5 * 2 ^ (n - 2) := by
  refine ⟨nondecreasingDyck_subword_UDD.bivariate, nondecreasingDyck_subword_UDD.totalGF, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa [nondecreasingDyck_subword_UDD.candidate, nondecreasingDyck_subword_UUU.closedForm,
    sub_eq_add_neg, add_comm, Int.reduceNeg] using nondecreasingDyck_subword_UDD.closed k

namespace nondecreasingDyck_subword_DDU

open nondecreasingDyck_subword_UUU (valleys good_node flat_node enumerator enum_node enum_empty
  enum_zero enum_right enum_good_zero enum_mark emptyWeight rightWeight value slope slope_sub
  slope_add slope_X slope_Y slope_one slope_F)
open nondecreasingDyck_subword_DU (pyramidWeight pyramid_series)
open PowerSeries

private abbrev occurrences := dyckSubwordCount [D, D, U]

private lemma occurrences_pair (a b : DyckStep) (l : List DyckStep) :
    occurrences (a :: b :: l) = occurrences (b :: l) +
      (if a = D ∧ b = D ∧ l.head? = some U then 1 else 0) := by
  unfold occurrences dyckSubwordCount
  rw [List.tails_cons, List.countP_cons]
  congr 1
  cases a <;> cases b <;> cases l with
  | nil => rfl
  | cons c l => cases c <;> rfl

-- The closing down step can only be the middle letter of a new DDU when the suffix starts up.
private lemma occurrences_join (l q : List DyckStep) (hq : q.head? ≠ some D) :
    occurrences (l ++ D :: q) = occurrences l + occurrences q +
      (if l.getLast? = some D ∧ q.head? = some U then 1 else 0) := by
  have hdown : occurrences (D :: q) = occurrences q := by
    cases q with
    | nil => rfl
    | cons a q => cases a <;> simp_all [occurrences_pair]
  induction l with
  | nil => simp [hdown, show occurrences [] = 0 from rfl]
  | cons a l ih =>
    cases l with
    | nil =>
      simp [occurrences_pair, hdown, show occurrences [a] = 0 by cases a <;> rfl]
    | cons b l =>
      have hh : (l ++ D :: q).head? = some U ↔ l.head? = some U := by cases l <;> simp
      simp only [List.cons_append, occurrences_pair, hh, List.getLast?_cons_cons]
      simp only [List.cons_append] at ih
      omega

private lemma count_node (p q : DyckWord) :
    occurrences (p.nest + q).toList = occurrences p.toList + occurrences q.toList +
      (if p ≠ 0 ∧ q ≠ 0 then 1 else 0) := by
  have hq : q.toList.head? = (if q = 0 then none else some U) := by
    by_cases h : q = 0
    · subst q; rfl
    · have hn := DyckWord.toList_ne_nil.mpr h
      simp [h, List.head?_eq_some_head hn, q.head_eq_U hn]
  have hp : (U :: p.toList).getLast? = some D ↔ p ≠ 0 := by
    by_cases h : p = 0
    · subst p; decide
    · have hn := DyckWord.toList_ne_nil.mpr h
      simp [h, List.getLast?_cons_of_ne_nil hn, List.getLast?_eq_some_getLast hn, p.getLast_eq_D hn]
  have hup : occurrences (U :: p.toList) = occurrences p.toList := by
    unfold occurrences dyckSubwordCount
    rw [List.tails_cons, List.countP_cons]
    rfl
  change occurrences ((U :: p.toList ++ [D]) ++ q.toList) = _
  rw [List.append_assoc, List.singleton_append, occurrences_join, hup]
  · by_cases h : q = 0
    · subst q
      simp [hp, show (0 : DyckWord).toList.head? = none from rfl]
    · simp [hp, hq, h]
  · rw [hq]; split <;> decide

private lemma occurrences_flat (p : DyckWord) (hp : valleys 0 p.toList = []) :
    occurrences p.toList = 0 := by
  rw [← DyckWord.ofTree_toTree p] at hp ⊢
  generalize p.toTree = t at hp ⊢
  induction t with
  | nil => rfl
  | node _ l r ih _ =>
    obtain ⟨hl, hr⟩ := (flat_node _ _).mp hp
    rw [DyckWord.ofTree, count_node, hr, ih hl]
    simp [show occurrences (0 : DyckWord).toList = 0 from rfl]

private noncomputable def weight (p : DyckWord) : Polynomial ℤ :=
  if IsNondecreasingDyckPath p then Polynomial.X ^ occurrences p.toList else 0

-- Among the pyramids allowed before a nonempty suffix, only the empty interior has no new DDU.
private noncomputable def joinWeight (p : DyckWord) : Polynomial ℤ :=
  if p = 0 then 1 else Polynomial.X * pyramidWeight p

private lemma weight_node (p q : DyckWord) :
    weight (p.nest + q) = weight p * emptyWeight q + joinWeight p * rightWeight [D, D, U] q := by
  simp only [weight, count_node, good_node, joinWeight, pyramidWeight, emptyWeight, rightWeight]
  by_cases hq : q = 0
  · subst q
    simp [show occurrences (0 : DyckWord).toList = 0 from rfl]
  · by_cases hp : p = 0
    · subst p
      simp [hq, show valleys 0 (0 : DyckWord).toList = [] from rfl,
        show occurrences (0 : DyckWord).toList = 0 from rfl, occurrences]
    · by_cases hf : valleys 0 p.toList = []
      · simp [hp, hq, hf, occurrences_flat p hf, pow_succ', mul_ite, occurrences]
      · simp [hp, hq, hf]

private lemma join_series : enumerator joinWeight = 1 + 𝒙 * (𝒚 * enumerator pyramidWeight) := by
  have h (p q : DyckWord) : joinWeight (p.nest + q) =
      (Polynomial.X * pyramidWeight p) * emptyWeight q +
      (0 : DyckWord → Polynomial ℤ) p * (0 : DyckWord → Polynomial ℤ) q := by
    simp only [joinWeight, add_eq_zero, DyckWord.nest_ne_zero, false_and, ite_false,
      pyramidWeight, flat_node]
    by_cases hq : q = 0 <;> simp [emptyWeight, hq]
  rw [enum_node _ _ _ _ _ h, enum_mark _ pyramidWeight (fun _ => rfl), enum_empty, enum_zero]
  simp [show joinWeight 0 = 1 from rfl]

local notation "F" => nondecreasingDyckSubwordBivariateGF [D, D, U]
local notation "T" => nondecreasingDyckSubwordTotalGF [D, D, U]

private lemma bivariate : (1 - 3 * 𝒙 + 𝒙 ^ 2 * (2 - 𝒚)) * F = (1 - 𝒙) * 𝒙 := by
  have h := enum_node _ _ _ _ _ weight_node
  rw [show enumerator weight = 1 + F from enum_good_zero [D, D, U] rfl, enum_empty, enum_right,
    join_series, show weight 0 = 1 from rfl, map_one, mul_one] at h
  linear_combination (1 - 𝒙) * h + 𝒙 ^ 2 * 𝒚 * F * pyramid_series

private lemma totalGF : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * T = (1 - 𝒛) * 𝒛 ^ 3 := by
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * 1) + 𝒙 * (F + F + F) - 𝒙 * (𝒙 * (F + F - 𝒚 * F)) := by
    linear_combination bivariate
  have e := congrArg value h
  simp [value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg slope h
  simp only [slope_sub, slope_add, slope_X, slope_Y, slope_one,
    slope_F [D, D, U] (by decide +kernel)] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + 𝒛 ^ 2 * e

-- A valley's preceding step is either U or D: at the level of total series,
-- the DU numerator splits into the UDU and DDU numerators.
private lemma totalGF_eq_sub : T = nondecreasingDyckSubwordTotalGF [D, U] -
    nondecreasingDyckSubwordTotalGF [U, D, U] := by
  have h : (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 ≠ 0 := by
    intro e
    have := congrArg PowerSeries.constantCoeff e
    simp at this
  apply mul_left_cancel₀ h
  linear_combination totalGF - nondecreasingDyck_subword_DU.2.1 + nondecreasingDyck_subword_UDU.2.1

private lemma closed (n : ℕ) (hn : 3 ≤ n) :
    10 * (nondecreasingDyckSubwordTotal [D, D, U] n : ℤ) =
      (10 * (n : ℤ) - 13) * (Nat.fib (2 * n) : ℤ) +
        (-4 * (n : ℤ) + 5) * (lucasNumber (2 * n) : ℤ) := by
  have h := congrArg (coeff n) totalGF_eq_sub
  simp only [map_sub, nondecreasingDyckSubwordTotalGF, coeff_mk] at h
  linear_combination 10 * h + nondecreasingDyck_subword_DU.2.2 n (by omega) -
    nondecreasingDyck_subword_UDU.2.2 n (by omega)

end nondecreasingDyck_subword_DDU

/-- **The subword $DDU$ in non-decreasing Dyck paths.** Let $F_{DDU}(x, y)$ and $D_{DDU}(x)$ be
the bivariate and univariate generating functions of the subword $DDU$ in non-decreasing Dyck
paths, let $d_{DDU}(n)$ be the total number of occurrences of $DDU$ over all non-decreasing Dyck
paths of semilength $n$, and let $F_n$ and $L_n$ denote the Fibonacci and Lucas numbers. Then
$$(1 - 3x + x^2(2 - y)) F_{DDU}(x, y) = (1 - x) x$$
in $\mathbb{Z}[y][[x]]$,
$$(1 - 3x + x^2)^2 D_{DDU}(x) = (1 - x) x^3$$
in $\mathbb{Z}[[x]]$, and for every $n \ge 3$,
$$10 d_{DDU}(n) = (10n - 13) F_{2n} + (-4n + 5) L_{2n}.$$

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 9
(`jis-2025-25.1.6-thm-9`). -/
public theorem nondecreasingDyck_subword_DDU :
    (1 - 3 * 𝒙 + 𝒙 ^ 2 * (2 - 𝒚)) * nondecreasingDyckSubwordBivariateGF [D, D, U] = (1 - 𝒙) * 𝒙 ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF [D, D, U] = (1 - 𝒛) * 𝒛 ^ 3 ∧
    ∀ n : ℕ, 3 ≤ n →
      10 * (nondecreasingDyckSubwordTotal [D, D, U] n : ℤ) =
        (10 * (n : ℤ) - 13) * (Nat.fib (2 * n) : ℤ) +
        (-4 * (n : ℤ) + 5) * (lucasNumber (2 * n) : ℤ) :=
  ⟨nondecreasingDyck_subword_DDU.bivariate, nondecreasingDyck_subword_DDU.totalGF,
    nondecreasingDyck_subword_DDU.closed⟩

end

end MetaMathlibExt
