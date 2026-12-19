/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Marginal estate awards for an indivisible priority block -/

@[expose] public section
namespace MathlibExt.GameTheory.UndividedClaimDollarBands
open Finset
universe u

/-- **Row of the marginal dollar served at a column.** Lay the ordered estate
units in rows of width $L$. A creditor has a single claim of length $L$; every
other claim has length one. Start the long claim in row $a$ at offset $b<L$.
Its consecutive priority block takes one unit from each column $h<L$: that
unit lies in the next row exactly when the starting offset is past $h$. Actual
awards stop at the available estate, so this describes who receives each increase.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 11.2, p. 200, compares awards as
assets vary. Random priority and the dollar layout are specified here. -/
def dollarRow (a b h : ℕ) := a + (if h<b then 1 else 0)

/-- **Sharp bounds on an undivided claim's chances of the next estate dollar.** Let $q>0$ and
$0<r<L$. One creditor claims $L$ units and every other creditor one unit, $qL+r$ units in all.
A priority order serves $aL+b$ units before the long claim, where $a<q$, $b<L$, and $b\le r$
if $a=q-1$ (a valid start). Then:

1. for a valid start $(a,b)$, the long claim's award $\min(L,t-(aL+b))$ at estate $t$
   (truncated subtraction) rises by one from $iL+h$ to $iL+h+1$, for $h<L$, exactly when
   $i$ is `dollarRow a b h`;
2. for every finitely supported probability distribution on valid starts, the probability
   that `dollarRow a b 0` is $i$ (by part 1, that the long claim receives the dollar from $iL$
   to $iL+1$) is at most $1/(q+1)$ for some $i\le q$ with $iL<qL+r$, and the probability that
   `dollarRow a b r` is $i$ (that it receives the dollar from $iL+r$ to $iL+r+1$) is at least
   $1/q$ for some $i<q$;
3. drawing $a<q$ and $j\le q$ independently and uniformly, and starting at $aL$ if $a<j$ and
   at $aL+r$ otherwise, gives valid starts;
4. under this draw, for $h<L$, the probability that `dollarRow` at column $h$ is $i$ (that the
   long claim receives the dollar from $iL+h$ to $iL+h+1$) is $1/(q+1)$ when $h<r$ and
   $i\le q$, and $1/q$ when $r\le h$ and $i<q$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 11.2, p. 200, discusses allocations
at different estates. The sharp simultaneous bounds and priority lottery are derived here. -/
theorem bands (q L r : ℕ) (qq : 0 < q) (hr : 0 < r) (hrL : r < L) :
    let legal := fun a b : ℕ => a<q ∧ b<L ∧ (a + 1=q → b≤r)
    let endow := fun a b t : ℕ => min L (t - (a * L + b))
    let chance := fun {J : Type u} [Fintype J] (w : J → ℝ) (a b : J → ℕ) i h =>
      ∑ j, if dollarRow (a j) (b j) h=i then w j else 0
    let off := fun a j : ℕ => if a<j then 0 else r
    let hits := fun i h : ℕ => ∑ j ∈ range (q + 1),∑ a ∈ range q,
      if dollarRow a (off a j) h=i then (1 : ℝ) else 0
    (∀ a b, legal a b → ∀ i h, h<L →
      (endow a b (i * L + h + 1)=endow a b (i * L + h) + 1 ↔ dollarRow a b h=i)) ∧
      (∀ {J : Type u} [Fintype J] (w : J → ℝ) (a b : J → ℕ),
        (∀ j, 0≤w j ∧ legal (a j) (b j)) → (∑ j, w j)=1 →
          (∃ i<q + 1, i * L < q * L + r ∧ chance w a b i 0≤1 / (q + 1)) ∧
            (∃ i<q, 1 / (q : ℝ)≤chance w a b i r)) ∧
      (∀ a<q,∀ j≤q, legal a (off a j)) ∧ ∀ i h, h<L →
        (h<r → i≤q → hits i h / ((q : ℝ) * (q + 1))=1 / (q + 1)) ∧
        (r≤h → i<q → hits i h / ((q : ℝ) * (q + 1))=1 / q) := by
  classical
  intro legal endow chance off hits
  have qp : 0<(q : ℝ) := by exact_mod_cast qq
  have q1 : 0<(q : ℝ) + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b cond i h hL; obtain ⟨_, bl, _⟩ := cond
    have bound (x y : ℕ) (lt : x<y) : x * L + L≤y * L := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right L lt
    dsimp [endow, dollarRow]; split_ifs with low
    all_goals rcases lt_trichotomy i a with left|same|right
    all_goals first | subst i; omega | have e := bound i a left; omega |
      have e := bound a i right; by_cases same : i=a + 1
      · subst i; rw [Nat.succ_mul]; omega
      · have e2 := bound (a + 1) i (by omega); rw [Nat.succ_mul] at e2; omega
  · intro J _ w a b valid mass
    have column k h (cap : ∀ j, dollarRow (a j) (b j) h<k) :
        (∑ i ∈ range k, chance w a b i h)=1 := by
      dsimp [chance]; rw [sum_comm]; convert mass using 1
      apply sum_congr rfl; intro j _; simp [cap j]
    have low := column (q + 1) 0 (fun j => by
      obtain ⟨small, _, _⟩ := (valid j).2; dsimp [dollarRow]; split_ifs <;> omega)
    have high := column q r (fun j => by
      obtain ⟨small, _, tail⟩ := (valid j).2; dsimp [dollarRow]; split_ifs <;> omega)
    constructor
    · by_contra! none; have strict := sum_lt_sum_of_nonempty
          (s := range (q + 1)) ⟨0, mem_range.mpr (by omega)⟩
          (fun i hi => none i (mem_range.mp hi) (by
            have := Nat.mul_le_mul_right L (Nat.lt_succ_iff.mp (mem_range.mp hi)); omega))
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, low] at strict
      have eq : ((q : ℝ) + 1) * (1 / (q + 1))=1 := by field_simp
      linarith only [strict, eq]
    · by_contra! none; have strict := sum_lt_sum_of_nonempty
          (s := range q) ⟨0, mem_range.mpr qq⟩ (fun i hi => none i (mem_range.mp hi))
      simp only [sum_const, card_range, nsmul_eq_mul, high] at strict
      have eq : (q : ℝ) * (1 / q)=1 := by field_simp
      linarith only [strict, eq]
  · intro a ha j _; dsimp [legal, off]; split_ifs <;> exact ⟨ha, by omega, by omega⟩
  · intro i h _; constructor
    · intro hr iq
      have row j (jq : j≤q) : (∑ a ∈ range q, if dollarRow a (off a j) h=i then (1 : ℝ) else 0)=
          1 - (if i=j then 1 else 0) := by
        have dst a : dollarRow a (off a j) h=(if a<j then a else a + 1) := by
          dsimp [dollarRow, off]; split_ifs <;> omega
        simp_rw [dst]; rcases lt_trichotomy i j with l|e|g
        · have test a : (if a<j then a else a + 1)=i ↔ a=i := by split_ifs <;> omega
          simp_rw [test]; simp [show i<q by omega, l.ne]
        · subst i; have zero a : (if a<j then a else a + 1)≠j := by split_ifs <;> omega
          simp [zero]
        · have test a : (if a<j then a else a + 1)=i ↔ a=i - 1 := by split_ifs <;> omega
          simp_rw [test]; simp [show i - 1<q by omega, g.ne']
      have value : hits i h=(q : ℝ) := by
        dsimp [hits]; rw [sum_congr rfl fun j hj => row j (by simpa using hj), sum_sub_distrib]
        simp [show i<q + 1 by omega]
      rw [value]; field_simp
    · intro hr iq; have test a j : dollarRow a (off a j) h=i ↔ a=i := by
        dsimp [dollarRow, off]; split_ifs <;> omega
      dsimp [hits]; simp_rw [test]; simp [iq]; field_simp

end MathlibExt.GameTheory.UndividedClaimDollarBands
