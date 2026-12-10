/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.CoarsenedSignalMarkovPerfect
import Mathlib.Tactic.NormNum

/-!
# Tests for coarsened signals and the high-signal Markov perfect equilibrium

Three coarsened games with `α = 1`, `r1 = 0`, `r2 = 1`, threshold `T = 1/2`, low-signal
probability `F T = 1/2` and high-signal posterior `pH = 3/4`, differing in the low-signal
posterior `pL`:
* `pL = 1/5`: `pH - pL = 11/20` exceeds `P(B) = 19/40`, so the high-signal profile is Markov
  perfect for every horizon `M ≥ 1`;
* `pL = 1/4`: `pH - pL = P(B) = 1/2`, the equality case, still Markov perfect; at E-state `1`,
  treating everyone ties with the high-signal value `1/2`;
* `pL = 2/5`: `pH - pL = 7/20` is below `P(B) = 23/40`, so it is not Markov perfect; computed
  directly, treating everyone at E-state `1` gives `23/40`, more than the high-signal value
  `1/2`.
-/

namespace DomainsTest.Biology.Epidemiology.CoarsenedSignalMarkovPerfect

open Domains.Biology.Epidemiology.CoarsenedSignalEquilibrium

-- The coarsened game with low-signal posterior `pL`.
private noncomputable def game (pL : ℝ) : DichotomousGame :=
  ⟨1, 0, 1, fun _ => 1 / 2, 1 / 2, 3 / 4, pL⟩

-- Above the threshold `pH - pL = P(B)`, the high-signal profile is Markov perfect,
example (M : ℕ) (hM : 1 ≤ M) : IsMarkovPerfect (game (1 / 5)) M highOnlyProfile :=
  (highOnlyProfile_isMarkovPerfect_iff (game (1 / 5)) M (by norm_num [game])
    (by norm_num [game]) hM (by norm_num [game]) (by norm_num [game]) (by norm_num [game])
    (by norm_num [game]) (by norm_num [game]) (by norm_num [game])).2
    (by norm_num [game, priorProb])

-- also at the threshold `pH - pL = P(B)`,
example (M : ℕ) (hM : 1 ≤ M) : IsMarkovPerfect (game (1 / 4)) M highOnlyProfile :=
  (highOnlyProfile_isMarkovPerfect_iff (game (1 / 4)) M (by norm_num [game])
    (by norm_num [game]) hM (by norm_num [game]) (by norm_num [game]) (by norm_num [game])
    (by norm_num [game]) (by norm_num [game]) (by norm_num [game])).2
    (by norm_num [game, priorProb])

-- where treating everyone at E-state `1` ties with the high-signal value,
example : totalValue (game (1 / 4)) (Function.update highOnlyProfile 0 fun _ => .treatAll) 0 1 =
    totalValue (game (1 / 4)) highOnlyProfile 0 1 := by
  simp [totalValue, bellmanStep, immediate, probOne, probBoth, probNone, treatProb, treatPost,
    highOnlyProfile, game, priorProb]
  norm_num

-- but not below the threshold `pH - pL = P(B)`:
example (M : ℕ) (hM : 1 ≤ M) : ¬ IsMarkovPerfect (game (2 / 5)) M highOnlyProfile := fun h =>
  absurd ((highOnlyProfile_isMarkovPerfect_iff (game (2 / 5)) M (by norm_num [game])
    (by norm_num [game]) hM (by norm_num [game]) (by norm_num [game]) (by norm_num [game])
    (by norm_num [game]) (by norm_num [game]) (by norm_num [game])).1 h)
    (by norm_num [game, priorProb])

-- there, treating everyone at E-state `1` gives `23/40`,
example : totalValue (game (2 / 5)) (Function.update highOnlyProfile 0 fun _ => .treatAll) 0 1 =
    23 / 40 := by
  simp [totalValue, bellmanStep, immediate, probOne, probBoth, probNone, treatProb, treatPost,
    highOnlyProfile, game, priorProb]
  norm_num

-- more than the high-signal value `1/2`.
example : totalValue (game (2 / 5)) highOnlyProfile 0 1 = 1 / 2 := by
  simp [totalValue, bellmanStep, immediate, probOne, probBoth, probNone, treatProb, treatPost,
    highOnlyProfile, game]
  norm_num

end DomainsTest.Biology.Epidemiology.CoarsenedSignalMarkovPerfect
