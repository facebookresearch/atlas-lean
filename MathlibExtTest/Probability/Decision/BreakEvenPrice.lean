/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.BreakEvenPrice
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the break-even price of a finite signal

The two-state, two-signal, two-action table of the page's exercise: the joint weights are
`(4, 3)/20` in the positive column and `(12, 1)/20` in the negative one, and the only nonzero
losses are `L(0, A) = 1` and `L(1, B) = 2`. Always `B` loses `8/20`, the informed policy `6/20`,
so the break-even price is `1/10`. At that fee both buying and skipping are optimal; above it
buying is not optimal, and a forced purchase is strictly worse than always `B`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Decision.BreakEvenPrice

open Finset MathlibExt.Probability.Decision.BreakEvenPrice

/-- Joint weights `w s y`: state `s` (rows) and signal `y` (columns; `0` positive, `1` negative). -/
noncomputable def w : Fin 2 → Fin 2 → ℝ := ![![4 / 20, 12 / 20], ![3 / 20, 1 / 20]]

/-- Losses `L s a`, with actions `0 = A` and `1 = B`. -/
def L : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 2]]

theorem inf'_fin_two (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (inf'_le f (mem_univ 0)) (inf'_le f (mem_univ 1))
  · refine le_inf' _ _ fun a _ => ?_
    fin_cases a
    · exact min_le_left _ _
    · exact min_le_right _ _

-- The break-even price of the exercise is `1/10`.
theorem breakEvenPrice_eq :
    ((univ.inf' univ_nonempty fun a => ∑ y, ∑ s, w s y * L s a) -
      ∑ y, univ.inf' univ_nonempty fun a => ∑ s, w s y * L s a) = 1 / 10 := by
  simp only [inf'_fin_two, Fin.sum_univ_two, w, L]
  norm_num

-- At the fee `1/10` both buying and skipping are optimal.
example :
    (∃ π : Fin 2 → Fin 2, (∀ π' : Fin 2 → Fin 2, 1 / 10 + ∑ y, ∑ s, w s y * L s (π y) ≤
        1 / 10 + ∑ y, ∑ s, w s y * L s (π' y)) ∧
      ∀ a, 1 / 10 + ∑ y, ∑ s, w s y * L s (π y) ≤ ∑ y, ∑ s, w s y * L s a) ∧
    (∃ a : Fin 2, (∀ a', ∑ y, ∑ s, w s y * L s a ≤ ∑ y, ∑ s, w s y * L s a') ∧
      ∀ π : Fin 2 → Fin 2, ∑ y, ∑ s, w s y * L s a ≤ 1 / 10 + ∑ y, ∑ s, w s y * L s (π y)) := by
  obtain ⟨-, hbuy, hskip⟩ := break_even_price w L (1 / 10)
  exact ⟨hbuy.2 breakEvenPrice_eq.ge, hskip.2 breakEvenPrice_eq.le⟩

-- Negative witness: at the fee `1/5`, above the break-even price, no plan that buys is optimal.
example : ¬ ∃ π : Fin 2 → Fin 2, (∀ π' : Fin 2 → Fin 2, 1 / 5 + ∑ y, ∑ s, w s y * L s (π y) ≤
      1 / 5 + ∑ y, ∑ s, w s y * L s (π' y)) ∧
    ∀ a, 1 / 5 + ∑ y, ∑ s, w s y * L s (π y) ≤ ∑ y, ∑ s, w s y * L s a := by
  intro h
  have := (break_even_price w L (1 / 5)).2.1.1 h
  simp only at this
  rw [breakEvenPrice_eq] at this
  norm_num at this

-- Without the option to skip, every fee above `1/10` makes each paid policy strictly worse than
-- always `B`, whose loss is `8/20`.
example (c : ℝ) (hc : 1 / 10 < c) (π : Fin 2 → Fin 2) :
    ∑ y, ∑ s, w s y * L s 1 < c + ∑ y, ∑ s, w s y * L s (π y) := by
  have hpol : ∑ y, univ.inf' univ_nonempty (fun a => ∑ s, w s y * L s a) ≤
      ∑ y, ∑ s, w s y * L s (π y) :=
    sum_le_sum fun y _ => inf'_le _ (mem_univ _)
  simp only [inf'_fin_two, Fin.sum_univ_two, w, L] at hpol ⊢
  norm_num at hpol ⊢
  linarith

-- The saving is nonnegative for signed weights too.
example (L : Bool → Bool → ℝ) (c : ℝ) :
    0 ≤ (univ.inf' univ_nonempty fun a => ∑ y, ∑ s,
          (if s = y then (1 : ℝ) else -1) * L s a) -
        ∑ y, univ.inf' univ_nonempty fun a => ∑ s, (if s = y then (1 : ℝ) else -1) * L s a :=
  (break_even_price (fun s y : Bool => if s = y then (1 : ℝ) else -1) L c).1.2

end MathlibExtTest.Probability.Decision.BreakEvenPrice
