/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # Resettable finite punishment in a discounted dilemma -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FiniteTriggerHorizon

/-- **Normalized value of complying with a finite punishment timer.** State zero is the
cooperative state, paying $C$ in each period. With $j$ periods left, compliance pays $P$
per period until cooperation resumes. Discounting by $d$ with the normalization $1-d$
gives continuation value $P+d^j(C-P)$, including $C$ at state zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, defines the permanent
Grim trigger. This finite-timer convention is defined here. -/
def value (C P d : ℝ) (j : ℕ) := P + d ^ j * (C - P)

/-- **Value of a finite deviation plan followed by compliance.** At zero, obeying earns $C$
and preserves cooperation, while a deviation earns $C+g$ and starts a $k$-period punishment.
At positive $j$, obeying earns $P$ and reduces the timer by one. A deviation earns $S$ and
resets the timer to $k$. In the list of moves true means deviate and false means comply;
after its last move play follows the prescribed continuation. This is one player's problem
against the fixed trigger strategy of the other player.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5 and Exercise 6.b, p. 131, concern
permanent punishment. The resettable finite plan model is defined here. -/
def plan (C P g S d : ℝ) (k : ℕ) : List Bool → ℕ → ℝ
  | [], j => value C P d j
  | h::t, j => (1 - d) * (if j=0 then (if h then C + g else C) else (if h then S else P))+
      d * plan C P g S d k t (if h then k else j - 1)

/-- **Deterrence at every timer state.** Assume $0≤d<1$, $P≤C$ and $S≤P$. For a fixed
nonnegative integer duration $k$, every finite deviation plan at each state $0≤j≤k$ is
weakly worse than compliance precisely when $(1-d)g≤d(C-P)(1-d^k)$. The right side is
zero for $k=0$. Weak inequality includes indifference at the boundary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 6.b, p. 131, asks about the discount
threshold for Grim. This finite-duration equivalence is proved here. -/
theorem deters (C P g S d : ℝ) (hd : d ∈ Set.Ico (0 : ℝ) 1) (spread : P ≤ C) (ps : S ≤ P) (k : ℕ) :
    (∀ moves : List Bool, ∀ j ≤ k, plan C P g S d k moves j ≤ value C P d j) ↔
      (1 - d) * g ≤ d * (C - P) * (1 - d ^ k) := by
  have back (j : ℕ) : value C P d (j + 1) = (1 - d) * P + d * value C P d j := by
    dsimp [value]; rw [pow_succ]; ring
  have mono {j : ℕ} (hj : j ≤ k) : value C P d k ≤ value C P d j := by
    dsimp [value]; apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.1 hd.2.le hj) (sub_nonneg.mpr spread)
  constructor
  · intro h; have z := h [true] 0 (Nat.zero_le _)
    simp only [plan, value, pow_zero, one_mul, ite_true] at z
    linarith
  · intro test w; induction w with
    | nil => intro j _; rfl
    | cons h w ih =>
      intro j hj; cases j with
      | zero =>
        cases h
        · have z := mul_le_mul_of_nonneg_left (ih 0 (Nat.zero_le _)) hd.1
          change (1 - d) * C + d * plan C P g S d k w 0 ≤ value C P d 0
          simp only [value, pow_zero, one_mul] at z ⊢; linarith
        · have z := mul_le_mul_of_nonneg_left (ih k le_rfl) hd.1
          simp only [plan, ite_true, value, pow_zero, one_mul] at *; linarith
      | succ j =>
        have le : j ≤ k := by omega
        cases h
        · change (1 - d) * P + d * plan C P g S d k w j ≤ _; rw [back]
          linarith [mul_le_mul_of_nonneg_left (ih j le) hd.1]
        · change (1 - d) * S + d * plan C P g S d k w k ≤ _; rw [back]
          linarith [mul_le_mul_of_nonneg_left ((ih k le_rfl).trans (mono le)) hd.1,
            mul_le_mul_of_nonneg_left ps (sub_nonneg.mpr hd.2.le)]

/-- **Finite versus infinite punishment at the boundary.** Suppose $0<d<1$, $P<C$, and a
positive cooperative temptation $g$. There exists a finite duration satisfying the timer's
deterrence condition exactly when $(1-d)g<d(C-P)$. Equality in the limiting bound never
suffices for a finite timer. Once a duration works, every larger one works.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, uses permanent punishment.
The finite existence and monotonicity criteria are proved here. -/
theorem finite_iff (C P g d : ℝ) (hd : d ∈ Set.Ioo (0 : ℝ) 1) (pc : P < C) :
    let D := d * (C - P); let A := (1 - d) * g
    ((∃ k : ℕ, A ≤ D * (1 - d ^ k)) ↔ A < D) ∧
      ∀ k m : ℕ, k ≤ m → A ≤ D * (1 - d ^ k) → A ≤ D * (1 - d ^ m) := by
  intro D A; have pos : 0 < D := mul_pos hd.1 (sub_pos.mpr pc)
  constructor
  · constructor
    · rintro ⟨k, h⟩; nlinarith [mul_pos pos (pow_pos hd.1 k)]
    · intro h; have room : 0 < (D - A) / D := div_pos (sub_pos.mpr h) pos
      obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one room hd.2
      refine ⟨k, ?_⟩; nlinarith [(lt_div_iff₀ pos).1 small]
  · intro k m km h; exact h.trans (mul_le_mul_of_nonneg_left (by
      linarith [pow_le_pow_of_le_one hd.1.le hd.2.le km]) pos.le)

end MathlibExt.GameTheory.FiniteTriggerHorizon
