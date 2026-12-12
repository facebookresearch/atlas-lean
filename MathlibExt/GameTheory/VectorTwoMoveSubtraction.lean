/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Sub.Unbundled.Basic
public import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Group.Nat

/-!
# Two subtraction vectors in finite dimension

A Boolean label selects one of two fixed moves, not a player. Both players have both labels.
The coordinate inequalities are checked before subtracting. The period and the winner test
concern outcomes of individual positions, not their Grundy numbers.
-/

@[expose] public section

namespace MathlibExt.GameTheory.VectorSubtraction

/-- **Rules for a two-move subtraction game.**
For a natural dimension $d$, each of two labels specifies a nonzero vector in $\mathbb N^d$.
Zero coordinates are allowed; the vectors need not be distinct. Either player may subtract a
listed vector from a position in $\mathbb N^d$ if no coordinate becomes negative.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, two-move ruleset; labels are an encoding used here. -/
structure Rules (d : ℕ) where
  step : Bool → Fin d → ℕ
  ne_zero : ∀ i, step i ≠ 0

variable {d : ℕ}

private theorem pos_coord {s : Fin d → ℕ} (h : s ≠ 0) : ∃ i, 0 < s i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨i, Nat.pos_of_ne_zero hi⟩

private theorem mass_lt {x s : Fin d → ℕ} (hs : s ≠ 0) (h : s ≤ x) :
    (∑ i, (x - s) i) < ∑ i, x i := by
  obtain ⟨i, hi⟩ := pos_coord hs
  refine Finset.sum_lt_sum (fun j _ => Nat.sub_le _ _) ⟨i, Finset.mem_univ _, ?_⟩
  change x i - s i < x i
  have hle : s i ≤ x i := h i
  omega

namespace Rules

/-- **Losing under normal play.**
In finite dimension $d$, take two fixed nonzero moves and a position $x$, all with natural
coordinates. A position loses for the player to act if no legal subtraction leaves a losing
reply position. A move $s$ requires $s_i\le x_i$ for every $i$. The residual uses natural
subtraction $\max(x_i-s_i,0)$, which equals the ordinary difference for a legal move.
A player without a legal move loses.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §§1 and 5, normal-play outcome convention. -/
def Loses (R : Rules d) (x : Fin d → ℕ) : Prop :=
  ∀ i, (h : R.step i ≤ x) → ¬ R.Loses (x - R.step i)
termination_by ∑ j, x j
decreasing_by exact mass_lt (R.ne_zero i) h

/-- **Paired translation vector.**
For two nonzero subtraction vectors on $d$ natural coordinates, where $d$ is finite, add the
vectors coordinate by coordinate to obtain the displacement of one translation.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, Definition 20. -/
def period (R : Rules d) : Fin d → ℕ := R.step false + R.step true

private lemma period_eq (R : Rules d) (i : Bool) : R.period = R.step i + R.step (!i) := by
  cases i <;> simp [period, add_comm]

/-- **The period has a positive coordinate.**
For two nonzero move vectors with natural coordinates in finite dimension $d$, their sum
is nonzero.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, Definition 20; auxiliary fact proved here. -/
theorem period_ne (R : Rules d) : R.period ≠ 0 := by
  obtain ⟨i, hi⟩ := pos_coord (R.ne_zero false)
  intro h
  have he := congrFun h i
  change R.step false i + R.step true i = 0 at he
  omega

private lemma not_lose_add (R : Rules d) {x : Fin d → ℕ} (hx : R.Loses x) (i : Bool) :
    ¬ R.Loses (x + R.step i) := by
  intro h
  rw [Loses] at h
  have he : x + R.step i - R.step i = x := funext fun j => Nat.add_sub_cancel _ _
  exact h i (fun j => Nat.le_add_left _ _) (by rw [he]; exact hx)

private lemma lose_period (R : Rules d) {x : Fin d → ℕ} (hx : R.Loses x) :
    R.Loses (x + R.period) := by
  rw [Loses]
  intro i _
  have he : x + R.period - R.step i = x + R.step (!i) := by
    rw [period_eq R i]; ext j; simp only [Pi.add_apply, Pi.sub_apply]; omega
  exact he ▸ not_lose_add R hx (!i)

/-- **Outcome period from the two legal subtractions.**
For any two nonzero move vectors in $\mathbb N^d$, with $d$ finite, and any natural vector
$x$ in that dimension, adding their sum to $x$ preserves whether the player to move loses.
Both players subtract only a vector that fits in every coordinate; no move means a loss.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, Lemma 4, recalled in §5 before Theorem 21. -/
theorem loses_add_period_iff (R : Rules d) (x : Fin d → ℕ) :
    R.Loses (x + R.period) ↔ R.Loses x := by
  refine ⟨fun h => ?_, lose_period R⟩
  rw [Loses] at h ⊢
  intro i hi hchild
  have he : (x - R.step i) + R.period = x + R.period - R.step i := by
    ext j
    have hj : R.step i j ≤ x j := hi j
    simp only [Pi.add_apply, Pi.sub_apply]; omega
  exact h i (fun j => (hi j).trans (Nat.le_add_right (x j) (R.period j)))
    (he ▸ lose_period R hchild)

/-- **Iterated translations preserve losing positions.**
For two fixed nonzero moves and a position $x$, all in $\mathbb N^d$ with $d$ finite, let $s$
be the sum of the moves. For every nonnegative integer $k$, positions $x+ks$ and $x$ have the
same normal-play outcome. Either player may subtract a move that fits coordinatewise, and a
player with no move loses.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, Definition 20 and Theorem 21. -/
theorem iter_period (R : Rules d) (x : Fin d → ℕ) (k : ℕ) :
    R.Loses (x + k • R.period) ↔ R.Loses x := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, loses_add_period_iff, ih]

end Rules

/-- **Number of whole copies that fit.**
For $s,x\in\mathbb N^d$ in finite dimension $d$, with $s$ nonzero, take
the least quotient $\lfloor x_i/s_i\rfloor$ among coordinates with $s_i>0$. This counts the
largest number of copies of $s$ that can be subtracted without a negative coordinate.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, Theorem 21 and Corollary 22; quotient formula proved here. -/
def copies (s x : Fin d → ℕ) (hs : s ≠ 0) : ℕ :=
  (Finset.univ.filter fun i => 0 < s i).inf' (by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hi⟩⟩)
    (fun i => x i / s i)

private lemma le_copies {s x : Fin d → ℕ} (hs : s ≠ 0) (k : ℕ) :
    k ≤ copies s x hs ↔ k • s ≤ x := by
  simp only [copies, Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.le_def]
  change (∀ i, 0 < s i → k ≤ x i / s i) ↔ ∀ i, k * s i ≤ x i
  constructor
  · intro h i
    by_cases hi : 0 < s i
    · exact (Nat.le_div_iff_mul_le hi).mp (h i hi)
    · simp [Nat.eq_zero_of_not_pos hi]
  · intro h i hi; exact (Nat.le_div_iff_mul_le hi).mpr (h i)

private lemma step_copies {s x : Fin d → ℕ} (hs : s ≠ 0) (h : s ≤ x) :
    copies s (x - s) hs + 1 = copies s x hs := by
  have rel (k : ℕ) : k ≤ copies s (x - s) hs ↔ k + 1 ≤ copies s x hs := by
    rw [le_copies, le_copies, succ_nsmul]
    constructor <;> intro hh i <;> have := hh i <;> have := h i <;>
      simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
  have hpos : 1 ≤ copies s x hs := (le_copies hs 1).mpr (by simpa using h)
  have h1 := (rel _).mp (le_refl _)
  have h2 := (rel (copies s x hs - 1)).mpr (by omega)
  omega

namespace Rules

/-- **Smallest representative along the period.**
Given two nonzero moves and a natural position $x$ in any finite dimension $d$, let $s$ be
the sum of the moves and $k$ the maximum number of copies of $s$ fitting inside $x$.
The representative has coordinate $\max(x_i-ks_i,0)$; the maximum records natural subtraction.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, Theorem 21 and the smallest-representative description. -/
def remainder (R : Rules d) (x : Fin d → ℕ) : Fin d → ℕ :=
  x - copies R.period x R.period_ne • R.period

/-- **Reduction to the boundary preserves the normal-play outcome.**
For two nonzero move vectors and any starting vector $x$ in finite-dimensional $\mathbb N^d$,
subtract as many whole copies of their sum as fit, producing $z$. Then $x$ loses exactly when
$z$ loses, and the sum does not fit inside $z$. Subtractions are coordinatewise, with
natural difference $\max(a-b,0)$. A player unable to subtract either move loses.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, Theorem 21, interpreted as translation by the displacement. -/
theorem loses_iff_remainder (R : Rules d) (x : Fin d → ℕ) :
    (R.Loses x ↔ R.Loses (R.remainder x)) ∧ ¬ R.period ≤ R.remainder x := by
  let k := copies R.period x R.period_ne
  have fit : k • R.period ≤ x := (le_copies R.period_ne k).mp le_rfl
  have decomp : R.remainder x + k • R.period = x := funext fun i => Nat.sub_add_cancel (fit i)
  refine ⟨?_, fun h => ?_⟩
  · simpa only [decomp] using iter_period R (R.remainder x) k
  have tooMany : (k + 1) • R.period ≤ x := by
    rw [succ_nsmul, ← decomp]
    intro i
    have hi : R.period i ≤ R.remainder x i := h i
    simp only [Pi.add_apply]; omega
  exact (Nat.not_succ_le_self k) ((le_copies R.period_ne _).mpr tooMany)

private lemma one_type (R : Rules d) (i : Bool) (x : Fin d → ℕ) (h : ¬ R.step (!i) ≤ x) :
    R.Loses x ↔ copies (R.step i) x (R.ne_zero i) % 2 = 0 := by
  by_cases hi : R.step i ≤ x
  · have hy : x - R.step i ≤ x := fun _ => Nat.sub_le _ _
    have ih := one_type R i (x - R.step i) (fun ho => h (ho.trans hy))
    have eqv : R.Loses x ↔ ¬ R.Loses (x - R.step i) := by
      conv_lhs => rw [Loses]
      constructor
      · exact fun hp => hp i hi
      · intro hp j hj
        by_cases hj' : j = i
        · simpa [hj'] using hp
        · have hji : j = !i := by cases i <;> cases j <;> simp_all
          exact (h (hji ▸ hj)).elim
    rw [eqv, ih]; have := step_copies (R.ne_zero i) hi; omega
  · have hc : ¬ 1 ≤ copies (R.step i) x (R.ne_zero i) := fun hn => hi (by
      simpa using (le_copies (R.ne_zero i) 1).mp hn)
    have hl : R.Loses x := by
      rw [Loses]; intro j hj
      cases i <;> cases j <;> simp_all
    simp [hl, show copies (R.step i) x (R.ne_zero i) = 0 by omega]
termination_by ∑ j, x j
decreasing_by exact mass_lt (R.ne_zero i) hi

/-- **Winner test using two quotient parities.**
For two nonzero moves and a position $x$ in $\mathbb N^d$ of arbitrary finite dimension,
first remove the largest whole multiple of their sum that fits in $x$. From the remaining
vector compute, separately for each move, the largest number of whole copies that fit. The
player on turn loses exactly when both counts are even. A count may be zero; coordinates of
a move may be zero. This decides the outcome without enumerating a game tree.

Source: Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1),
arXiv:2307.12458v1, 23 July 2023, §5, Algorithm 1 and Corollary 22; the explicit parity test
is verified here, without a bit-complexity claim. -/
theorem loses_iff_even_copies (R : Rules d) (x : Fin d → ℕ) :
    R.Loses x ↔ ∀ i, copies (R.step i) (R.remainder x) (R.ne_zero i) % 2 = 0 := by
  obtain ⟨he, hb⟩ := R.loses_iff_remainder x
  rw [he, Loses]
  let z := R.remainder x
  have branch (i : Bool) (hi : R.step i ≤ z) :
      ¬ R.Loses (z - R.step i) ↔ copies (R.step i) z (R.ne_zero i) % 2 = 0 := by
    have noOther : ¬ R.step (!i) ≤ z - R.step i := by
      intro h; apply hb; rw [period_eq R i]
      intro j
      have hj : R.step (!i) j ≤ z j - R.step i j := h j
      have hij : R.step i j ≤ z j := hi j
      change R.step i j + R.step (!i) j ≤ z j
      omega
    rw [one_type R i _ noOther]; have := step_copies (R.ne_zero i) hi; omega
  constructor
  · intro h i; by_cases hi : R.step i ≤ z
    · exact (branch i hi).mp (h i hi)
    · have h0 : ¬ 1 ≤ copies (R.step i) z (R.ne_zero i) := fun hn => hi (by
        simpa using (le_copies (R.ne_zero i) 1).mp hn)
      change copies (R.step i) z (R.ne_zero i) % 2 = 0; omega
  · intro h i hi; exact (branch i hi).mpr (h i)

end Rules

end MathlibExt.GameTheory.VectorSubtraction
