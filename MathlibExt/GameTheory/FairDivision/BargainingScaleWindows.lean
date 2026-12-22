/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-! # Currency windows for indivisible two-person bargains -/

@[expose] public section
namespace MathlibExt.GameTheory.BargainingScaleWindows

/-- **Value of the worse-off party after a currency conversion.** Agreement $i$ gives
positive utility gains $x_i,y_i$ over disagreement. Only a single agreement may be
chosen; lotteries and transfers are unavailable. The first party's units are converted
at rate $s>0$ before the smaller of the two gains is compared across agreements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, describes feasible
pairs and disagreement. The discrete menu and scaled minimum criterion are defined here. -/
def guarantee {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) (i : Fin n) := min (s * x i) (y i)

/-- **Every efficient menu entry has its own scale window, with only adjacent boundary ties.**
Index the agreements in strictly increasing first-party gain and strictly decreasing
second-party gain. A proposal maximizes the smaller converted gain exactly when its
comparisons at the adjacent indices both hold: its lower scale threshold is the next
second gain divided by its own first gain, and its upper threshold is its own second
gain divided by the preceding first gain. At a missing neighbor there is no constraint.
At its own balance rate it wins strictly. Two distinct winners must be adjacent, and
the scale is then determined by the two entries. The underlying preferences and the
finite feasible menu have not changed, only the unit of one person's gains.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, concerns attainable
utilities. The finite nonconvex menu and its adjacent switching windows are analyzed here. -/
theorem windows {n : ℕ} (x y : Fin n → ℝ) (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (up : StrictMono x) (down : StrictAnti y) :
    let wins := fun s i => ∀ j, guarantee x y s j ≤ guarantee x y s i
    (∀ s>0,∀ i, wins s i ↔
      (∀ j : Fin n, j.val=i.val + 1 → y j / x i≤s) ∧
      (∀ j : Fin n, i.val=j.val + 1 → s≤y i / x j)) ∧
      (∀ i, let s := y i / x i; 0<s ∧ ∀ j, j≠i → guarantee x y s j < guarantee x y s i) ∧
      ∀ s>0,∀ i j, i<j → wins s i → wins s j → j.val=i.val + 1 ∧ s=y j / x i := by
  intro wins
  have pair (s : ℝ) (pos : 0<s) {i j : Fin n} (ij : i<j) :
      (guarantee x y s j ≤ guarantee x y s i ↔ y j ≤ s * x i) ∧
      (guarantee x y s i ≤ guarantee x y s j ↔ s * x i ≤ y j) := by
    have xx := mul_lt_mul_of_pos_left (up ij) pos; have yy := down ij
    dsimp [guarantee]; grind
  refine ⟨?_, ?_, ?_⟩
  · intro s pos i; constructor
    · intro w; constructor <;> intro j aj
      · apply (div_le_iff₀ (xp i)).2; exact (pair s pos (show i<j by omega)).1.1 (w j)
      · apply (le_div_iff₀ (xp j)).2; exact (pair s pos (show j < i by omega)).2.1 (w j)
    · rintro ⟨lo, hi⟩ j; rcases lt_trichotomy i j with ij|eq|ji
      · let a : Fin n := ⟨i.val + 1, by omega⟩
        have aj : a≤j := by change i.val + 1≤j.val; omega
        exact (pair _ pos ij).1.2 ((down.antitone aj).trans ((div_le_iff₀ (xp i)).1 (lo a rfl)))
      · rw [eq]
      · let a : Fin n := ⟨i.val - 1, by omega⟩; have ja : j≤a := by change j.val ≤ i.val - 1; omega
        have bound := (le_div_iff₀ (xp a)).1 (hi a (by dsimp [a]; omega))
        exact (pair _ pos ji).2.2 ((mul_le_mul_of_nonneg_left (up.monotone ja) pos.le).trans bound)
  · intro i s; have sp : 0<s := div_pos (yp i) (xp i)
    have id : s * x i=y i := div_mul_cancel₀ _ (xp i).ne'
    refine ⟨sp, ?_⟩; intro j ne; dsimp [guarantee]; rw [id, min_self]
    rcases lt_or_gt_of_ne ne with l|l
    · exact (min_le_left ..).trans_lt ((mul_lt_mul_of_pos_left (up l) sp).trans_eq id)
    · exact (min_le_right ..).trans_lt (down l)
  · intro s pos i j ij wi wj; have e := le_antisymm ((pair _ pos ij).2.1 (wj i))
        ((pair _ pos ij).1.1 (wi j))
    refine ⟨?_, (eq_div_iff (xp i).ne').2 e⟩; by_contra no
    let a : Fin n := ⟨i.val + 1, by omega⟩
    have ia : i<a := by change i.val < i.val + 1; omega
    have aj : a<j := by change i.val + 1<j.val; omega
    exact ((down aj).not_ge (((pair _ pos ia).1.1 (wi a)).trans_eq e))

end MathlibExt.GameTheory.BargainingScaleWindows
