/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.HousingImprovement

/-!
# Tests for improvements for an agent in a housing market

In main's three-agent market, agent `i` owns house `i`, and the preferences from best to worst are
`1, 0, 2` for agent `0`, `0, 2, 1` for agent `1` and `0, 1, 2` for agent `2`.

* Agent `2` moving house `1` to the top, `1, 0, 2`, is an improvement for agent `1`.
* Agent `2` moving house `1` to the bottom, `0, 2, 1`, is not: house `1` falls below house `2`,
  which agent `2` finds acceptable.
* Agent `0` swapping houses `0` and `2`, `1, 2, 0`, is not an improvement for agent `1`: it
  changes agent `0`'s ranking of two houses other than house `1`.
* Changing agent `1`'s own preference is never an improvement for agent `1`.
* Under the first improvement, `acceptable_iff` carries house `0`'s acceptability to agent `2` over.
-/

namespace MathlibExtTest.GameTheory.Matching.HousingImprovement

open MathlibExt.GameTheory.Matching HousingMarket StableMechanism

/-- The three-agent market's preferences with agent `2` ranking `1, 0, 2` (best first). -/
def raised : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3) := fun i =>
  rankOrder (![rank3 1 0, rank3 0 2, rank3 1 0] i) (by revert i; decide)

/-- The three-agent market's preferences with agent `2` ranking `0, 2, 1` (best first). -/
def lowered : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3) := fun i =>
  rankOrder (![rank3 1 0, rank3 0 2, rank3 0 2] i) (by revert i; decide)

/-- The three-agent market's preferences with agent `0` ranking `1, 2, 0` (best first). -/
def swapped : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3) := fun i =>
  rankOrder (![rank3 1 2, rank3 0 2, rank3 0 1] i) (by revert i; decide)

instance (i : Fin 3) : DecidableRel (raised i).lt := by
  dsimp only [raised]
  infer_instance

instance (i : Fin 3) : DecidableRel (lowered i).lt := by
  dsimp only [lowered]
  infer_instance

instance (i : Fin 3) : DecidableRel (swapped i).lt := by
  dsimp only [swapped]
  infer_instance

-- Agent `2` ranking house `1` first is an improvement for agent `1`.
theorem raised_isImprovementFor : threeAgentMarket.IsImprovementFor raised 1 :=
  ⟨rfl, by decide, by decide⟩

-- Agent `2` ranking house `1` last is not an improvement for agent `1`: house `1` falls below
-- house `2`, which agent `2` finds acceptable.
example : ¬ threeAgentMarket.IsImprovementFor lowered 1 := by
  rintro ⟨-, h2, -⟩
  revert h2
  decide

-- Agent `0` swapping houses `0` and `2` is not an improvement for agent `1`.
example : ¬ threeAgentMarket.IsImprovementFor swapped 1 := by
  rintro ⟨-, -, h3⟩
  revert h3
  decide

-- Changing agent `1`'s own preference is never an improvement for agent `1`.
example (T : MathlibExt.Order.StrictTotalOrder (Fin 3)) (hT : T ≠ threeAgentMarket.pref 1) :
    ¬ threeAgentMarket.IsImprovementFor (Function.update threeAgentMarket.pref 1 T) 1 := by
  rintro ⟨h1, -, -⟩
  exact hT (by simpa using h1)

-- The market's own preferences are an improvement for every agent.
example (i : Fin 3) : threeAgentMarket.IsImprovementFor threeAgentMarket.pref i :=
  threeAgentMarket.isImprovementFor_self i

-- By `acceptable_iff`, house `0`, which agent `2` ranks first, stays acceptable to agent `2` under
-- the improvement.
example : 0 = threeAgentMarket.endowment 2 ∨ (raised 2).lt 0 (threeAgentMarket.endowment 2) :=
  (raised_isImprovementFor.acceptable_iff (j := 2) (by decide) (k := 0) (by decide)).2
    (Or.inr (by decide))

end MathlibExtTest.GameTheory.Matching.HousingImprovement
