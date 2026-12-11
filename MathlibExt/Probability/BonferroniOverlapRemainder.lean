/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact remainder for a truncated inclusion–exclusion sum -/

@[expose] public section

namespace FiniteEventFamily

open Finset

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- **Intersection layer of an indexed event family.**
On finite outcomes of real weight $w$, let $H(x)$ be the finite set of event indices containing
$x$. For $j\ge0$, add the masses of the common intersections of all $j$-element index sets.
At $j=0$ the unique intersection is the whole space. Different indices may name identical events.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, §A.3, Claim A.3, p. 450, groups intersections of a finite
probability space by size. Here weights need not sum to one, and the empty layer is defined. -/
noncomputable def intersectionLayer (w : Ω → ℝ) (H : Ω → Finset I) (j : ℕ) : ℝ :=
  ∑ S ∈ univ.powersetCard j, ∑ x, if S ⊆ H x then w x else 0

private theorem layer_eq (w : Ω → ℝ) (H : Ω → Finset I) (j : ℕ) :
    intersectionLayer w H j = ∑ x, w x * ((H x).card.choose j : ℝ) := by
  unfold intersectionLayer
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have h : (univ.powersetCard j).filter (· ⊆ H x) = (H x).powersetCard j := by
    ext S; simp [mem_powersetCard, and_comm]
  rw [← sum_filter, h, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

/-- **Inclusion–exclusion sum stopped after a prescribed layer.**
On a finite weighted outcome space with finite event indices, $H(x)$ lists the events true at
$x$. Start with singleton-event masses and alternate signs through intersections of $k$ events.
For $k=0$ the sum is empty; layers beyond the number of events contribute zero.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, §A.3, Claim A.3, p. 450, uses successive partial sums for
probabilities. Here signed weights and arbitrary natural cutoffs are permitted in the definition. -/
noncomputable def partialUnion (w : Ω → ℝ) (H : Ω → Finset I) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ) ^ j * intersectionLayer w H (j + 1)

private theorem partial_point (h k : ℕ) :
    (if h = 0 then 0 else (1 : ℝ)) - (∑ j ∈ range k, (-1 : ℝ)^j * h.choose (j+1)) =
      (-1 : ℝ)^k * (if h = 0 then 0 else ((h-1).choose k : ℝ)) := by
  cases h with
  | zero => simp
  | succ h =>
    have key : ∑ j ∈ range (k+1), (-1 : ℝ)^j * (h+1).choose j = (-1 : ℝ)^k * h.choose k := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := h) (m := k))
    rw [sum_range_succ'] at key
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at key
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← key]
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
    ring

/-- **Exact signed error after truncating inclusion–exclusion.**
For finite outcomes with real weights and finitely many indexed events, let $h(x)$ count how
many events contain $x$. Union mass minus the alternating sum through layer $k$ equals $(-1)^k$
times the sum over $h(x)>0$ of $w(x)\binom{h(x)-1}{k}$. The lower index $k$ is any natural
number; the coefficient is zero when $k\ge h(x)$. In the formula natural subtraction denotes
$\max(h(x)-1,0)$. No normalization or independence is needed, even for repeated events.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, §A.3, Claim A.3, p. 450, gives the alternating bounds for
finite probability spaces; Claim A.4, p. 451, is the second-order lower bound. The exact
multiplicity-weighted remainder for each cutoff is derived here. -/
theorem union_sub_partial_eq (w : Ω → ℝ) (H : Ω → Finset I) (k : ℕ) :
    (∑ x, if (H x).card = 0 then 0 else w x) - partialUnion w H k =
      (-1 : ℝ)^k * ∑ x, w x * (if (H x).card = 0 then 0 else (((H x).card-1).choose k : ℝ)) := by
  simp only [partialUnion, layer_eq, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  calc _ = w x * ((if (H x).card = 0 then 0 else 1) -
        ∑ j ∈ range k, (-1 : ℝ)^j * ((H x).card.choose (j+1))) := by
        rw [mul_sub, mul_sum, mul_ite, mul_zero, mul_one]
        congr 1
        exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [partial_point]; ring

/-- **Bonferroni bounds and their equality criterion.**
For finitely many events on a finite space with nonnegative real weights, union mass is at least
the alternating partial sum through any even layer $k$, and at most that sum for odd $k$.
Equality holds precisely if every outcome of positive weight belongs to at most $k$ events.
The weights need not be uniform or normalized and no independence is assumed.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, Claims A.3–A.4, pp. 450–451, states the parity bounds for
finite probabilities, including singleton masses minus pair masses as a lower bound. Here the
nonnegative weights may have arbitrary total mass, and exact equality is characterized. -/
theorem bonferroni_with_equality (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (H : Ω → Finset I) (k : ℕ) :
    let U := ∑ x, if (H x).card = 0 then 0 else w x
    (Even k → partialUnion w H k ≤ U) ∧ (Odd k → U ≤ partialUnion w H k) ∧
      (U = partialUnion w H k ↔ ∀ x, 0 < w x → (H x).card ≤ k) := by
  dsimp only
  let q (x : Ω) : ℝ := if (H x).card = 0 then 0 else (((H x).card-1).choose k : ℝ)
  have hq x : 0 ≤ q x := by dsimp [q]; split <;> positivity
  have hsum := sum_nonneg (s := univ) (fun x _ => mul_nonneg (hw x) (hq x))
  have he := union_sub_partial_eq w H k
  change _ = (-1 : ℝ)^k * (∑ x, w x * q x) at he
  refine ⟨fun hk => ?_, fun hk => ?_, ?_⟩
  · rw [hk.neg_one_pow, one_mul] at he; linarith
  · rw [hk.neg_one_pow, neg_one_mul] at he; linarith
  · rw [← sub_eq_zero, he, mul_eq_zero]
    simp only [pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0), false_or]
    rw [sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hw x) (hq x))]
    simp only [mem_univ, forall_const]
    have zero_iff x : q x = 0 ↔ (H x).card ≤ k := by
      dsimp [q]
      split_ifs with hz
      · simp [hz]
      · rw [Nat.cast_eq_zero, Nat.choose_eq_zero_iff]; omega
    constructor
    · intro hz x hx
      exact (zero_iff x).mp ((mul_eq_zero.mp (hz x)).resolve_left hx.ne')
    · intro h x
      by_cases hz : w x = 0
      · rw [hz, zero_mul]
      · rw [(zero_iff x).mpr (h x (lt_of_le_of_ne (hw x) (Ne.symm hz))), mul_zero]

/-- **Pair-intersection lower bound for a finite event union.**
On finitely many outcomes with nonnegative weights, add the masses of all indexed events and
subtract the masses of intersections over all unordered pairs of distinct indices. The result
is at most the mass of the union. Repeated events with distinct labels are allowed, and no
independence assumption is made.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Appendix A, Claim A.4, p. 451, states this lower bound for a finite
probability space. Here the total nonnegative weight need not be one. -/
theorem pair_intersection_lower_bound (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (H : Ω → Finset I) :
    intersectionLayer w H 1 - intersectionLayer w H 2 ≤
      ∑ x, if (H x).card = 0 then 0 else w x := by
  simpa [partialUnion, sum_range_succ, sub_eq_add_neg] using
    (bonferroni_with_equality w hw H 2).1 (by decide)

end FiniteEventFamily
