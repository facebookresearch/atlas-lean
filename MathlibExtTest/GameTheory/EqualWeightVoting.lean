/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EqualWeightVoting
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.WeightedVoting

-- An attainable quota of unit votes gives every voter the same share, for all committee sizes.
example (n q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (i : Fin n) :
    shapleyFormula (weightedGame (fun _ : Fin n => 1) q hq) i = 1 / (n : ℝ) := by
  simpa [hqn] using shapleyFormula_constWeight 1 q hq i

-- Three unit voters cannot reach five. Equal weights alone do not imply power 1/3.
example (i : Fin 3) : shapleyFormula (weightedGame (fun _ : Fin 3 => 1) 5 (by decide)) i = 0 := by
  simpa using shapleyFormula_constWeight 1 5 (by decide) i

-- Non-unit weights; a quota exactly equal to the total still counts as attainable.
example (i : Fin 4) : shapleyFormula (weightedGame (fun _ : Fin 4 => 3) 12 (by decide)) i = 1 / 4 := by
  simpa using shapleyFormula_constWeight 3 12 (by decide) i

-- No weight and a positive quota: equality of the shares still holds, but their sum is zero.
example (i : Fin 2) : shapleyFormula (weightedGame (fun _ : Fin 2 => 0) 1 (by decide)) i = 0 := by
  simpa using shapleyFormula_constWeight 0 1 (by decide) i
