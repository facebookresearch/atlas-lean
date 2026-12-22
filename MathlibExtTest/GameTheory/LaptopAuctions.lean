/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.LaptopAuctions
import Mathlib.Tactic

open MathlibExt.GameTheory LaptopAuctions
open scoped NNReal

namespace MathlibExtTest.GameTheory.LaptopAuctions

-- A tie in the first sale is off the equilibrium path. Flipping its priority changes C's
-- second bid by 100 because it changes whether B still wants a laptop in the final auction.
example : policy (fun _ => true) 2 (.second (4, 4)) = 100 ∧
    policy (fun _ => false) 2 (.second (4, 4)) = 0 := by norm_num [policy, sale]

private noncomputable def immediate : Position → ℝ≥0
  | .second _ => 100
  | p => policy (fun _ => true) 2 p

-- After B has bought, C can wait. Bidding C's immediate value 100 instead wins at price 99
-- and strictly reduces C's utility, even when C still uses the prescribed last-round plan.
example : let t : Fin 3 → Bool := fun _ => true
    let g := subgame t (.second (4, 9))
    g.payoff 2 (policy t) = 100 ∧ g.payoff 2 (Function.update (policy t) 2 immediate) = 1 := by
  norm_num [subgame, transcript, terminalUtility, policy, sale, immediate, Function.update]

-- At a complete off-path history B wins twice. An overbid is admissible: B pays 4 and 101,
-- gets only one value of 100, and ends with negative utility. C wins round two at price 3.
example (s : Fin 4 → Position → ℝ≥0) (t : Fin 3 → Bool) :
    let p := Position.done (4, 9) (8, 3) (1000, 101)
    (subgame t p).payoff 1 s = -5 ∧ (subgame t p).payoff 2 s = 97 := by
  norm_num [subgame, transcript, terminalUtility, sale]

-- An alternative can change both C's bids, including bids contingent on either pair of earlier
-- public reports. The equilibrium comparison is for the full plan, not just a single bid.
example (h : ℝ≥0 × ℝ≥0) (z : Position → ℝ≥0) (t : Fin 3 → Bool) :
    (subgame t (.second h)).payoff 2 (Function.update (policy t) 2 z) ≤
      (subgame t (.second h)).payoff 2 (policy t) :=
  ((subgame t (.second h)).isNash_iff_update_le _).mp (equilibrium_everywhere t (.second h)) 2 z

private noncomputable def overbid : Position → ℝ≥0
  | .second _ => 101
  | .last _ _ => 101
  | p => policy (fun _ => true) 2 p

-- After opening bids `(1,0)`, C bids 101 against D's 99 and then 101 at the history
-- `(101,99)`. C buys twice, paying 99 and then B's bid 100, for utility `-99`; the policy gives 1.
example (t : Fin 3 → Bool) :
    let g := subgame t (.second (1, 0))
    g.payoff 2 (policy t) = 1 ∧ g.payoff 2 (Function.update (policy t) 2 overbid) = -99 := by
  norm_num [subgame, transcript, terminalUtility, policy, sale, overbid, Function.update]

-- Flipping only the final-round priority at equal bids `(100,100)` changes the winner, not the
-- price.
example : let l : ℝ≥0 × ℝ≥0 := (100, 100)
    (sale (![true, true, true] 2) l) = (true, 100) ∧
      (sale (![true, true, false] 2) l) = (false, 100) := by
  norm_num [sale]

#print axioms MathlibExt.GameTheory.LaptopAuctions.equilibrium_everywhere
#print axioms MathlibExt.GameTheory.LaptopAuctions.equilibrium_sales
#print axioms MathlibExt.GameTheory.LaptopAuctions.returning_payoffs

end MathlibExtTest.GameTheory.LaptopAuctions
