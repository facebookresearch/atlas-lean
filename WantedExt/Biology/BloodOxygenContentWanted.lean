/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-! # Oxygen content of blood -/

@[expose] public section

namespace WantedExt.Biology.BloodOxygenContentWanted

open Set

/-- The oxygen content of blood (mL O₂ per dL of blood) for hemoglobin concentration `Hb`
(g/dL), oxygen saturation `S` and oxygen partial pressure `P` (mmHg), with oxygen-binding
capacity `K` (mL O₂ per g hemoglobin) and solubility coefficient `α` (mL/dL/mmHg): the sum of
the oxygen bound to hemoglobin, `K * Hb * S`, and the oxygen dissolved in plasma, `α * P`.
Arora and Tantia (Indian J. Crit. Care Med. 23 (2019), section "Oxygen Binds to Hemoglobin") use
Hüfner's constant `K = 1.39` mL O₂ per g hemoglobin and `α = 0.00314` mL/dL/mmHg at 37 °C. -/
def bloodOxygenContent (K Hb S α P : ℝ) : ℝ :=
  K * Hb * S + α * P

/-- The oxygen content of blood is the sum of the oxygen bound to hemoglobin and the oxygen
dissolved in plasma: for hemoglobin concentration `Hb ≥ 0` (g/dL), oxygen saturation
`S ∈ [0, 1]` and oxygen partial pressure `P ≥ 0` (mmHg), with oxygen-binding capacity `K > 0`
(mL O₂ per g hemoglobin) and solubility coefficient `α > 0` (mL/dL/mmHg),
`bloodOxygenContent K Hb S α P = K * Hb * S + α * P` (mL O₂ per dL of blood). The dissolved
term `α * P` is proportional to the partial pressure, as Henry's law says.

At fixed saturation and partial pressure the content is affine in the hemoglobin
concentration, with slope `K * S` and intercept `α * P`, so at positive saturation distinct
hemoglobin concentrations give distinct contents: saturation alone does not determine content.
The saturation is taken as an input (it comes from the oxygen–hemoglobin dissociation curve,
which is not modeled here).

With Hüfner's constant `K = 1.39` and `α = 0.00314` at 37 °C, at `Hb = 15` g/dL, `S = 1` and
`P = 100` mmHg the bound term is `20.85` mL/dL (which the cited review rounds to about `20`)
and the dissolved term is `0.314` mL/dL (about `0.3`).

Sources: S. Arora and P. Tantia, "Physiology of oxygen transport and its determinants in
intensive care unit", Indian Journal of Critical Care Medicine 23(Suppl 3) (2019), S172–S177,
https://doi.org/10.5005/jp-journals-10071-23246, section "Oxygen Binds to Hemoglobin" under
"Transport of Oxygen in Blood — From Alveoli to the Tissues" (content equation and constants),
with Henry's law for oxygen in blood in "Oxygen Dissolves in Blood" and partial pressure in
"Oxygen in the Atmosphere"; J. G. Betts
et al., Anatomy and Physiology 2e, OpenStax, 2022, Section 22.4, Gas Exchange,
https://openstax.org/books/anatomy-and-physiology-2e/pages/22-4-gas-exchange. -/
public theorem_wanted blood_oxygen_content
    {K Hb S α P : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hHb : 0 ≤ Hb) (hS : S ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P) :
    bloodOxygenContent K Hb S α P = K * Hb * S + α * P ∧
    (∀ h : ℝ, 0 ≤ h → bloodOxygenContent K h S α P = (K * S) * h + α * P) ∧
    (0 < S → ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ →
      bloodOxygenContent K h₁ S α P = bloodOxygenContent K h₂ S α P → h₁ = h₂) ∧
    bloodOxygenContent 1.39 15 1 0.00314 100 = 20.85 + 0.314 ∧
    ((1.39 : ℝ) * 15 * 1 = 20.85 ∧ (0.00314 : ℝ) * 100 = 0.314)

end WantedExt.Biology.BloodOxygenContentWanted
