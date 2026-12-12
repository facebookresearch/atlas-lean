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

/-! # Securing a payout share with nontransferable pool tickets -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LockedTicketPool
open Finset

/-- **Payout fraction after adding tickets to a live pool.** The winning outcome's
outstanding tickets have total stake $v>0$, including the bettor's locked stake $h$.
Adding stake $x≥0$ to that outcome changes both the numerator and the denominator.
The payout fraction is a share of the distributable pot, not a return per new dollar.
Tickets already assigned to other outcomes cannot be moved or sold.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 2.1.1, p. 34, introduces betting
payoffs indexed by the outcome. The pool fraction with locked tickets is defined here. -/
def fraction (v h x : ℝ) := (h + x) / (v + x)

/-- **A required payout share fixes the unique least-cost ticket portfolio.** For a
finite outcome set assume $0≤h_i<v_i$ and a target $0≤t<1$. The least new
stake in pool $i$ is the positive part of $tv_i-h_i$ divided by $1-t$. Their sum is
the exact cash requirement, and no other portfolio of that cost guarantees $t$.
Thus a budget supports exactly the targets whose cash requirement does not exceed it.
If some original fraction lies below the target, this minimum budget cannot guarantee
any larger fraction, even if the extra cash could instead be divided arbitrarily.
Some outcomes can need no top-up even when the minimum bill is positive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 2.1.1, p. 34, considers a betting
game. The all-outcome guarantee and its cash requirement are derived here. -/
theorem cover {I : Type*} [Fintype I] (v h : I → ℝ) (locked : ∀ i, 0 ≤ h i)
    (outside : ∀ i, h i < v i) (t : ℝ) (tar : t ∈ Set.Ico 0 1) :
    let x := fun i => max 0 (t * v i - h i) / (1 - t); let C := ∑ i, x i
    let safe := fun r (y : I → ℝ) => ∀ i, 0 ≤ y i ∧ r ≤ fraction (v i) (h i) (y i)
    (∀ y, safe t y ↔ ∀ i, x i ≤ y i) ∧
      (∀ B, (∃ y, safe t y ∧ (∑ i, y i) ≤ B) ↔ C ≤ B) ∧
      (∀ y, safe t y → ((∑ i, y i)=C ↔ y=x)) ∧
      (∀ i, x i=0 ↔ t ≤ h i / v i) ∧
      ((∃ i, h i / v i < t) → IsGreatest {r | ∃ y, safe r y ∧ (∑ i, y i) ≤ C} t) ∧
      ∀ i, 0 ≤ fraction (v i) (h i) (x i) ∧ fraction (v i) (h i) (x i) < 1 := by
  intro x C safe
  have d := sub_pos.mpr tar.2; have vp i := (locked i).trans_lt (outside i)
  have nx i : 0 ≤ x i := div_nonneg (le_max_left ..) d.le
  have law i y (pos : 0 ≤ y) : t ≤ fraction (v i) (h i) y ↔ t * v i - h i ≤ y * (1 - t) := by
    dsimp [fraction]; rw [le_div_iff₀ (add_pos_of_pos_of_nonneg (vp i) pos)]
    constructor <;> intro z <;> linarith only [z]
  have bound y : safe t y ↔ ∀ i, x i ≤ y i := by
    constructor
    · intro good i; obtain ⟨pos, val⟩ := good i
      apply (div_le_iff₀ d).2; exact max_le (mul_nonneg pos d.le) ((law _ _ pos).1 val)
    · intro hi i; have pos := (nx i).trans (hi i)
      exact ⟨pos, (law _ _ pos).2 ((le_max_right ..).trans ((div_le_iff₀ d).1 (hi i)))⟩
  have base := (bound x).2 (fun _ => le_rfl)
  have uniq y (good : safe t y) : (∑ i, y i)=C ↔ y=x := by
    constructor
    · intro eq; funext i; symm; exact (sum_eq_sum_iff_of_le
        (fun i (_ : i ∈ univ) => (bound y).1 good i)).1 eq.symm i (mem_univ i)
    · rintro rfl; rfl
  refine ⟨bound, ?_, uniq, ?_, ?_, ?_⟩
  · intro B; exact ⟨fun ⟨y, h, cap⟩ => (sum_le_sum (fun i _ => (bound _).1 h i)).trans cap,
      fun cap => ⟨x, base, cap⟩⟩
  · intro i; dsimp [x]; rw [div_eq_zero_iff, or_iff_left d.ne', le_div_iff₀ (vp i)]; grind
  · rintro ⟨j, short⟩; refine ⟨⟨x, base, le_rfl⟩, ?_⟩; rintro r ⟨y, good, cap⟩
    by_contra! gt; have ok : safe t y := fun i => ⟨(good i).1, gt.le.trans (good i).2⟩
    have all := (bound y).1 ok
    have eq := (uniq y ok).1 (le_antisymm cap (sum_le_sum (fun i _ => all i)))
    have tight : fraction (v j) (h j) (x j)=t := by
      have pos := (div_lt_iff₀ (vp j)).1 short
      apply (div_eq_iff (add_pos_of_pos_of_nonneg (vp j) (nx j)).ne').2
      have k := div_mul_cancel₀ (max 0 (t * v j - h j)) d.ne'; change x j * (1 - t)=_ at k
      rw [max_eq_right (by linarith)] at k; linarith only [k]
    have wrong := (good j).2; rw [eq, tight] at wrong; linarith
  · intro i; dsimp [fraction]; have den := add_pos_of_pos_of_nonneg (vp i) (nx i)
    exact ⟨div_nonneg (add_nonneg (locked i) (nx i)) den.le,
      (div_lt_one den).2 (by linarith [outside i])⟩

end MathlibExt.GameTheory.LockedTicketPool
