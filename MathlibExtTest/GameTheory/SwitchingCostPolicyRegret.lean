/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SwitchingCostPolicyRegret
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.Regret

namespace MathlibExtTest.GameTheory.SwitchingCostPolicyRegret

private def path : Fin 3 → Bool := ![false, true, true]
private def base (_ : Fin 3) (i : Bool) : ℝ := if i then 1 else 0

-- The switch at round 1 is not charged until round 2. It raises both entries at round 2,
-- but the always-false comparator would not pay the charge on its own history.
example : switchingLoss base 1 (priorActions path 1) false = 0 ∧
    switchingLoss base 2 (priorActions path 2) false = 1 ∧
    switchingLoss base 2 (priorActions path 2) true = 2 ∧
    switchingLoss base 2 (fun _ => false) false = 0 := by
  norm_num [switchingLoss, delayedSwitch, priorActions, path, base]

-- A switch on the final action does not contribute to the delayed count.
example : ∑ t, delayedSwitch (priorActions (![false, false, true] : Fin 3 → Bool) t) = 0 := by
  norm_num [Fin.sum_univ_three, delayedSwitch, priorActions]

-- With nonzero losses, external regret remains 2; policy regret adds the single charged switch.
example : pathExternalRegret (switchingLoss base) path = 2 ∧ pathPolicyRegret (switchingLoss base) path = 3 := by
  have hb : pathExternalRegret (fun t _ => base t) path = 2 := by
    norm_num [pathExternalRegret, externalRegret, expectedLoss, cumulativeLoss, base, path,
      Fin.sum_univ_three, Fintype.sum_bool]
    exact_mod_cast (show (Finset.univ.filter fun i : Fin 3 => path i = true).card = 2 by decide)
  obtain ⟨he, hp⟩ := switching_regret_path base path
  exact ⟨he.trans hb, by rw [hp, hb]; norm_num [Fin.sum_univ_three, delayedSwitch, priorActions, path]⟩

end MathlibExtTest.GameTheory.SwitchingCostPolicyRegret
