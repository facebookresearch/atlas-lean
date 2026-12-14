/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ConvenienceHaldane
import Mathlib.Tactic.NormNum

/-!
# Tests for the Haldane relation of the convenience rate law

For one substrate and one product with unit coefficients, the relation reads
`b / a = (kPlus / kMinus) * Kb / Ka`. With `a = Ka = Kb = 1`, `b = 2`, `kPlus = 2`, `kMinus = 1`
and `E = 1` the rate vanishes, and the relation gives `2 = 2`.
-/

namespace DomainsTest.Biology.Dynamics.ConvenienceHaldane

open MathlibExt.Biology.Dynamics.ConvenienceKinetics

example (a Ka b Kb E kPlus kMinus : ℝ) (ha : 0 < a) (hb : 0 < b) (hE : 0 < E)
    (hkMinus : 0 < kMinus) (hKa : 0 < Ka) (hKb : 0 < Kb)
    (hv : E * (kPlus * (a / Ka) - kMinus * (b / Kb)) /
      ((1 + a / Ka) + (1 + b / Kb) - 1) = 0) :
    b / a = kPlus / kMinus * Kb / Ka := by
  have h := convenience_haldane_relation (nA := 1) (nB := 1) (fun _ => 1) (fun _ => 1)
    (fun _ => a) (fun _ => Ka) (fun _ => b) (fun _ => Kb) E kPlus kMinus (fun _ => ha)
    (fun _ => hb) hE hkMinus (fun _ => hKa) (fun _ => hKb)
    (by simpa [Finset.sum_range_succ] using hv)
  simpa using h

example :
    (∏ _j : Fin 1, (2 : ℝ) ^ 1) / (∏ _i : Fin 1, (1 : ℝ) ^ 1) =
      2 / 1 * (∏ _j : Fin 1, (1 : ℝ) ^ 1) / (∏ _i : Fin 1, (1 : ℝ) ^ 1) :=
  convenience_haldane_relation (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 2) (fun _ => 1) 1 2 1 (fun _ => one_pos) (fun _ => two_pos) one_pos one_pos
    (fun _ => one_pos) (fun _ => one_pos) (by norm_num)

end DomainsTest.Biology.Dynamics.ConvenienceHaldane
