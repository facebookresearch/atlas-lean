/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.VolunteeringDilemma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.VolunteeringDilemma

namespace MathlibExtTest.GameTheory.VolunteeringDilemma

-- Nobody volunteers: zero even for a nonvolunteer. Exactly one volunteer earns less than
-- the free rider. Bool profiles designate the actual moves, rather than random types.
example : reward (0 : Fin 2) ![false, false] = 0 ∧ reward (0 : Fin 2) ![true, false] = 1000 ∧
    reward (1 : Fin 2) ![true, false] = 1500 := by
  norm_num [reward, show (![false, false] : Fin 2 → Bool) = (fun _ => false) by decide,
    show (![true, false] : Fin 2 → Bool) ≠ (fun _ => false) by decide]

-- Heterogeneous independent probabilities: if player 0 abstains, two distinct opponents
-- volunteer with probabilities 1/2 and 1/3, so player 0 earns 1000 in expectation.
example : expected ![0, 1 / 2, 1 / 3] (0 : Fin 3) = 1000 := by
  rw [expected_eq]; norm_num [Fin.prod_univ_succ]

-- Against the two-person equilibrium probability even a non-equilibrium unilateral mixture
-- earns precisely the volunteer's reward. This checks indifference against all mixed moves.
example (q : ℝ) : expected (Function.update (fun _ : Fin 2 => rate 2) 0 q) 0 = 1000 := by
  rw [expected_deviation, rate_two]; norm_num; ring

-- Both pure symmetric profiles fail with rivals, whereas a lone player volunteers for sure.
example : SymmetricEquilibrium 1 1 ∧ ¬ SymmetricEquilibrium 2 0 ∧ ¬ SymmetricEquilibrium 2 1 := by
  have one : rate 1 = 1 := by norm_num [rate]
  rw [symmetricEquilibrium_iff (n := 1) (by decide), symmetricEquilibrium_iff (n := 2) (by decide),
    symmetricEquilibrium_iff (n := 2) (by decide), one, rate_two]
  norm_num

end MathlibExtTest.GameTheory.VolunteeringDilemma
