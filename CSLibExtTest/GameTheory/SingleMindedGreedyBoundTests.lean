/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.SingleMindedGreedyBound

/-!
# Square-root welfare bound regressions

The tight family on four goods runs through the actual scan and has ratio exactly `2 = √4`;
on nine goods the rational witness has ratio `3`. The general bound is applied to a market
where the optimum differs from the greedy welfare.
-/

open Cslib.GameTheory.SingleMinded

namespace SingleMindedGreedyBoundTests

/-! ### Tight family, `m = 4`, whole bundle bid `2` -/

/-- All five keys are `1`; the whole bundle is first in priority and is the only winner. -/
example : winners (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) = [none] := by decide +kernel

example : scanOrder (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) = tightOrder 4 := by
  decide +kernel

example : greedyWelfare (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) = 2 := by decide +kernel

example : welfare (tightBid (m := 4) (2 : ℚ)) (tightUnits 4) = 4 := by decide +kernel

/-- The optimum is `4` and the ratio is exactly `2`. -/
example : optWelfare (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) = 4 := by
  have := tight_optWelfare (m := 4) (c := (2 : ℚ)) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast this

example : optWelfare (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) =
    2 * greedyWelfare (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) :=
  tight_optWelfare_eq_mul (by norm_num) (by norm_num) (by norm_num)

/-- With the whole bundle last in priority the unit bidders win the ties instead. -/
example : winners (tightReq 4) (tightBid (2 : ℚ)) ((List.finRange 4).map some ++ [none]) =
    [some 0, some 1, some 2, some 3] := by decide +kernel

/-- A bid slightly above `√m` on the whole bundle still wins alone; slightly below, it loses. -/
example : winners (tightReq 4) (tightBid (21 / 10 : ℚ)) ((List.finRange 4).map some ++ [none]) =
    [none] := by decide +kernel
example : winners (tightReq 4) (tightBid (19 / 10 : ℚ)) (tightOrder 4) =
    [some 0, some 1, some 2, some 3] := by decide +kernel

/-! ### Tight family, `m = 9 = 3²`, rational witness -/

example : greedyWelfare (tightReq 9) (tightBid (3 : ℚ)) (tightOrder 9) = 3 := by decide +kernel

example : optWelfare (tightReq 9) (tightBid (3 : ℚ)) (tightOrder 9) =
    3 * greedyWelfare (tightReq 9) (tightBid (3 : ℚ)) (tightOrder 9) :=
  tight_optWelfare_eq_mul (by norm_num) (by norm_num) (by norm_num)

/-- No factor below `√m` works on the real tight family. -/
example (α : ℝ)
    (h : optWelfare (tightReq 4) (tightBid √(4 : ℝ)) (tightOrder 4) ≤
      α * greedyWelfare (tightReq 4) (tightBid √(4 : ℝ)) (tightOrder 4)) : 2 ≤ α := by
  have := sqrt_card_le_of_tight (m := 4) (by norm_num) (by exact_mod_cast h)
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [h4] using this

/-! ### The bound on a market whose optimum differs from the greedy welfare -/

/-- Goods `a, b`: `6` on `{a, b}` against `4` on `{a}` and `4` on `{b}`. The greedy welfare is
`6`, the singletons have welfare `8`, and `8² = 64 ≤ 2 · 6² = 72`. -/
private def capReq : Fin 3 → Finset (Fin 2) := ![{0, 1}, {0}, {1}]
private def capBid : Fin 3 → ℚ := ![6, 4, 4]

example : welfare capBid {1, 2} = 8 := by decide +kernel
example : IsFeasible capReq {1, 2} := by decide +kernel

example : welfare capBid {1, 2} ^ 2 ≤ 2 * greedyWelfare capReq capBid (List.finRange 3) ^ 2 := by
  have h := sq_welfare_le_card_mul_sq_greedyWelfare capReq capBid (List.finRange 3)
    (T := {1, 2}) (fun t _ => List.mem_finRange t) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  simpa using h

/-- The optimum here is `8`, between the greedy welfare `6` and `√2 · 6`. -/
example : optWelfare capReq capBid (List.finRange 3) = 8 := by decide +kernel

/-! ### Participation, repeated positions, and the sharp bid -/

/-- The bound still applies when a comparator bidder appears twice in the priority list. -/
example : welfare capBid {1, 2} ^ 2 ≤ 2 * greedyWelfare capReq capBid [0, 2, 1, 2] ^ 2 := by
  have h := sq_welfare_le_card_mul_sq_greedyWelfare capReq capBid [0, 2, 1, 2] (T := {1, 2})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using h

/-- A feasible bidder outside the scan can be worth more than the entire participating market. -/
example : let req : Fin 2 → Finset (Fin 1) := ![{0}, {0}]
    let bid : Fin 2 → ℚ := ![1, 100]
    IsFeasible req {1} ∧ (1 : Fin 2) ∉ [0] ∧
      greedyWelfare req bid [0] = 1 ∧ welfare bid {1} = 100 ∧
      ¬ welfare bid {1} ^ 2 ≤ Fintype.card (Fin 1) * greedyWelfare req bid [0] ^ 2 := by
  decide +kernel

/-- First priority alone is not enough: bidding `1/2` for all four goods loses to the units. -/
example : winners (tightReq 4) (tightBid (1 / 2 : ℚ)) (tightOrder 4) =
    [some 0, some 1, some 2, some 3] := by decide +kernel

end SingleMindedGreedyBoundTests
