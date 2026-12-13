/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Project switches when a firm can replace borrowing with cash -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CashFundedProjectLadder
open Finset

/-- **Project surplus after financing its cash shortfall.** A firm can select one
project. Project $j$ has net operating surplus $V_j$ and requires $K_j$ units of
capital. Internal cash $w$ carries no premium; the shortfall costs $c$ per borrowed
unit beyond the costs already included in net surplus. Surplus and the money left
outside the project are measured relative to keeping the initial endowment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
returns. The project menu and financing spread are specified here. -/
def profit (K V : ℕ → ℝ) (c w : ℝ) (j : ℕ) := V j - c * max 0 (K j - w)

/-- **Interlaced cash-switch prices determine all project surplus differences.**
Take projects zero through $n$ with real capital requirements and a
strictly positive borrowing spread. Between each successive pair of capital costs
choose a strictly interior cash level. Set the surplus increments to the spread
times the distance from each chosen level to the next capital cost, starting at zero
surplus. At any real cash balance, a project maximizes profit exactly between its
neighboring switches, with no lower bound for the first or upper bound for the last.
Both endpoints are included. Conversely any surplus table tying each neighboring
pair at its chosen switch agrees with this one up to its initial surplus. Hence
recording the adjacent ties suffices even without observing the profits themselves.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternatives.
The menu realization and the recovery of surplus differences are established here. -/
theorem switches (n : ℕ) (K t : ℕ → ℝ) (c : ℝ) (spread : 0 < c)
    (interlace : ∀ i < n, K i < t i ∧ t i < K (i + 1)) :
    let V := fun j => ∑ i ∈ range j, c * (K (i + 1) - t i)
    (∀ w j, j ≤ n → ((∀ h ≤ n, profit K V c w h ≤ profit K V c w j) ↔
      (∀ i, j = i + 1 → t i ≤ w) ∧ (j < n → w ≤ t j))) ∧
      ∀ H : ℕ → ℝ, (∀ i < n, profit K H c (t i) i = profit K H c (t i) (i + 1)) ↔
        ∀ j ≤ n, H j = H 0 + V j := by
  intro V; have inc i : V (i + 1) = V i + c * (K (i + 1) - t i) := sum_range_succ ..
  have up i (hi : i < n) w :
      let x := profit K V c w i; let y := profit K V c w (i + 1)
      (x ≤ y ↔ t i ≤ w) ∧ (y ≤ x ↔ w ≤ t i) := by
    have ⟨lt, gt⟩ := interlace i hi; dsimp [profit]; rw [inc]
    by_cases l : w ≤ K i
    · rw [max_eq_right (sub_nonneg.mpr l), max_eq_right (sub_nonneg.mpr (l.trans (lt.trans gt).le))]
      have z := mul_pos spread (sub_pos.mpr lt)
      constructor <;> constructor <;> intro _ <;> nlinarith
    · by_cases r : K (i + 1) ≤ w
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge l)), max_eq_left (sub_nonpos.mpr r)]
        have z := mul_pos spread (sub_pos.mpr gt)
        constructor <;> constructor <;> intro _ <;> nlinarith
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge l)),
          max_eq_right (sub_nonneg.mpr (le_of_not_ge r))]
        have eq : V i + c * (K (i + 1) - t i) - c * (K (i + 1) - w)
            -(V i - c * 0) = c * (w - t i) := by
          ring
        constructor <;> constructor <;> intro h
        · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left spread).mp (by linarith only [h, eq]))
        · linarith only [eq, mul_nonneg spread.le (sub_nonneg.mpr h)]
        · by_contra no; have pos := mul_pos spread (sub_pos.mpr (lt_of_not_ge no))
          linarith only [pos, h, eq]
        · linarith only [eq, mul_nonpos_of_nonneg_of_nonpos spread.le (sub_nonpos.mpr h)]
  have mono {i j : ℕ} (le : i ≤ j) (hj : j < n) : t i ≤ t j := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (ih (by omega)).trans ((interlace j (by omega)).2.trans
        (interlace (j + 1) hj).1).le
  constructor
  · intro w j hj; constructor
    · intro opt; constructor
      · rintro i rfl; exact (up i (by omega) w).1.mp (opt i (by omega))
      · intro lt; exact (up j lt w).2.mp (opt (j + 1) (by omega))
    · rintro ⟨lower, upper⟩ h hh; rcases le_total h j with le|le
      · cases j with
        | zero =>
          have z : h = 0 := by omega
          subst h; rfl
        | succ j =>
          have all (i : ℕ) (k : i ≤ j) : profit K V c w i ≤ profit K V c w (i + 1) :=
            (up i (by omega) w).1.mpr ((mono k (by omega)).trans (lower j rfl))
          have path (s : ℕ) (lo : h ≤ s) (stop : s ≤ j + 1) :
              profit K V c w h ≤ profit K V c w s := by
            induction s, lo using Nat.le_induction with
            | base => rfl
            | succ s l ih => exact (ih (by omega)).trans (all s (by omega))
          exact path _ le le_rfl
      · induction h, le using Nat.le_induction with
        | base => rfl
        | succ h t0 ih => exact ((up h (by omega) w).2.mpr
            ((upper (by omega)).trans (mono t0 (by omega)))).trans (ih (by omega))
  · intro H; have atSwitch i (hi : i < n) :
        profit K H c (t i) i = profit K H c (t i) (i + 1) ↔
          H (i + 1) = H i + c * (K (i + 1) - t i) := by
      have e := interlace i hi; dsimp [profit]; rw [max_eq_left (sub_nonpos.mpr e.1.le),
        max_eq_right (sub_nonneg.mpr e.2.le)]; constructor <;> intro h <;> linarith
    constructor
    · intro ties j hj; induction j with
      | zero => simp [V]
      | succ j ih => rw [(atSwitch j (by omega)).1 (ties j (by omega)),
          ih (by omega), inc]; ring
    · intro eq i hi; apply (atSwitch i hi).2; rw [eq (i + 1) (by omega), eq i hi.le, inc]; ring

end MathlibExt.GameTheory.CashFundedProjectLadder
