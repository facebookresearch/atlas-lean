/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Oxygen content of blood

The oxygen content of blood: the oxygen bound to hemoglobin plus the oxygen dissolved in plasma.
-/

@[expose] public section

namespace WantedExt.Biology.BloodOxygenContentWanted

/-- The oxygen content of blood (mL O₂ per dL of blood) for hemoglobin concentration `Hb`
(g/dL), oxygen saturation `S` and oxygen partial pressure `P` (mmHg), with oxygen-binding
capacity `K` (mL O₂ per g hemoglobin) and solubility coefficient `α` (mL/dL/mmHg): the sum of
the oxygen bound to hemoglobin, `K * Hb * S`, and the oxygen dissolved in plasma, `α * P`.
Arora and Tantia (Indian J. Crit. Care Med. 23 (2019), section "Oxygen Binds to Hemoglobin") use
Hüfner's constant `K = 1.39` mL O₂ per g hemoglobin and `α = 0.00314` mL/dL/mmHg at 37 °C. -/
def bloodOxygenContent (K Hb S α P : ℝ) : ℝ :=
  K * Hb * S + α * P

end WantedExt.Biology.BloodOxygenContentWanted
