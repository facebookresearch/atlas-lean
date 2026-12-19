/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What reversed loss orders reveal under a partial reinstatement -/

@[expose] public section
namespace MathlibExt.GameTheory.ReinstatementOrderLosses

/-- **Total indemnity when the first paid claim partially restores cover.** Two losses
$a,b$ are both within the original limit $L$. The first is paid in full. A fraction $t$
of that payment is restored to the available cover before settling the second loss,
so the second payment cannot exceed $L-a+ta$. No further premium is deducted from
the quoted total. Reversing the event order reverses which claim restores capacity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns a
limited asset pool and claims. The successive restoration payment is defined here. -/
def paid (L t a b : ℝ) := a + min b (L - a + t * a)

/-- **Two order quotes either separate the claims or leave a sharp interval.** Suppose
$0<t<1$, both claims lie in $[0,L]$, and $S=a+b>L$. Full reinstatement pays $S$. Let
$P,Q$ be the partial totals in the two event orders. If $P<S$ then $a=(P-L)/t$; if
$Q<S$ then $b=(Q-L)/t$. Thus if either partial quote falls short of total loss, that quote
and the full quote identify both claims. If $P=Q=S$,
another ordered pair gives the same observations precisely when its first loss $x$
lies in $[\max(S-L,(S-L)/t),\min(L,S-(S-L)/t)]$ and its second loss is $S-x$. The
endpoints are included. The observations concern successive payments, not knowledge
of the amount of each individual insurer payment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, defines a claims
problem. The order experiment with partial reinstatement is derived here. -/
theorem inverse (L t a b : ℝ) (rate : t ∈ Set.Ioo 0 1) (af : a ∈ Set.Icc 0 L)
    (bf : b ∈ Set.Icc 0 L) (excess : L < a + b) :
    let S := a + b; let P := paid L t a b; let Q := paid L t b a; let E := (S - L) / t
    let fit := fun x y => x ∈ Set.Icc 0 L ∧ y ∈ Set.Icc 0 L ∧
      paid L 1 x y=S ∧ paid L t x y=P ∧ paid L t y x=Q
    paid L 1 a b=S ∧ (P < S → a=(P - L) / t) ∧ (Q < S → b=(Q - L) / t) ∧
      (P < S ∨ Q < S → ∀ x y, fit x y ↔ x=a ∧ y=b) ∧
      (P=S ∧ Q=S ↔ E ≤ a ∧ E ≤ b) ∧
      (P=S → Q=S → ∀ x y, fit x y ↔ y=S - x ∧ x ∈ Set.Icc (max (S - L) E) (min L (S - E))) := by
  intro S P Q E fit
  have tp := rate.1
  have pos : 0 < E := div_pos (sub_pos.mpr excess) tp
  have full x y (h : y ≤ L) : paid L 1 x y=x + y := by
    dsimp [paid]; rw [show L - x + 1 * x=L by ring, min_eq_left h]
  have form x y : paid L t x y=min (x + y) (L + t * x) := by
    dsimp [paid]; rcases le_total y (L - x + t * x) with l|l
    · rw [min_eq_left l, min_eq_left (by linarith only [l])]
    · rw [min_eq_right l, min_eq_right (by linarith only [l])]; ring
  have pa : P=min S (L + t * a) := form a b
  have qb : Q=min S (L + t * b) := by dsimp [Q, S]; rw [form, add_comm b a]
  have small x M (eq : M=min S (L + t * x)) (lt : M < S) : x=(M - L) / t := by
    apply (eq_div_iff tp.ne').2; rcases le_total S (L + t * x) with l|l
    · rw [eq, min_eq_left l] at lt; exact (lt_irrefl _ lt).elim
    · rw [eq, min_eq_right l]; ring
  have sat x : min S (L + t * x)=S ↔ E ≤ x := by
    rw [min_eq_left_iff]; dsimp only [E]; rw [div_le_iff₀ tp]; constructor <;> intro z <;> linarith
  have actual : fit a b := ⟨af, bf, full _ _ bf.2, rfl, rfl⟩
  refine ⟨actual.2.2.1, small a P pa, small b Q qb, ?_, ?_, ?_⟩
  · intro seen x y; constructor
    · rintro ⟨_, hy, tot, left, right⟩; rw [full _ _ hy.2] at tot
      have l : P=min S (L + t * x) := by rw [← left, form, tot]
      have r : Q=min S (L + t * y) := by rw [← right, form, add_comm y x, tot]
      rcases seen with z|z
      · have eq := (small x P l z).trans (small a P pa z).symm
        exact ⟨eq, by dsimp [S] at tot; linarith only [eq, tot]⟩
      · have eq := (small y Q r z).trans (small b Q qb z).symm
        exact ⟨by dsimp [S] at tot; linarith only [eq, tot], eq⟩
    · rintro ⟨rfl, rfl⟩; exact actual
  · rw [pa, qb, sat, sat]
  · intro lp rq x y; constructor
    · rintro ⟨hx, hy, tot, l, r⟩; rw [full _ _ hy.2] at tot
      rw [form, tot, lp, sat] at l; rw [form, add_comm y x, tot, rq, sat] at r
      exact ⟨by linarith only [tot], max_le (by linarith only [tot, hy.2]) l,
        le_min hx.2 (by linarith only [tot, r])⟩
    · rintro ⟨eq, lo, hi⟩; obtain ⟨rangeX, ex⟩ := max_le_iff.mp lo
      obtain ⟨xl, ey⟩ := le_min_iff.mp hi
      have tot : x + y=S := by linarith only [eq]
      have yl : y ≤ L := by linarith only [eq, rangeX]
      refine ⟨⟨pos.le.trans ex, xl⟩,⟨by linarith only [ey, eq, pos], yl⟩, ?_, ?_, ?_⟩
      · rw [full _ _ yl, tot]
      · rw [form, tot, lp]; exact (sat _).2 ex
      · rw [form, add_comm y x, tot, rq]; apply (sat _).2; linarith only [ey, eq]

end MathlibExt.GameTheory.ReinstatementOrderLosses
