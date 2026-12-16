/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.HendersonHasselbalch
import Mathlib.Tactic.Linarith

/-!
# Bicarbonate buffer of blood

The pH of blood plasma from its bicarbonate concentration and carbon dioxide partial pressure, as
the instance of the Henderson–Hasselbalch equation
(`Domains.Biology.Biochemistry.HendersonHasselbalch.henderson_hasselbalch`) with acid
`0.03 * P_CO₂`, base `[HCO₃⁻]` and `pKa = 6.1`.
-/

@[expose] public section

namespace Domains.Biology.Physiology.BloodBicarbonateBuffer

/-- **Bicarbonate buffer of blood.** In blood plasma at body temperature, dissolved carbon
dioxide and bicarbonate set the pH through
`pH = 6.1 + log₁₀ ([HCO₃⁻] / (0.03 * P_CO₂))`, with bicarbonate concentration `[HCO₃⁻]`
(`HCO3`) in mmol/L and carbon dioxide partial pressure `P_CO₂` (`PCO2`) in mmHg. Here
`log₁₀` is `Real.logb 10`.

Carbon dioxide, water, carbonic acid, hydrogen ion and bicarbonate are related by
`CO₂ + H₂O ⇌ H₂CO₃ ⇌ H⁺ + HCO₃⁻`, the first step catalysed by carbonic anhydrase; dissolved
carbon dioxide has concentration `[CO₂] = s * P_CO₂` (Henry's law) with solubility coefficient
`s = 0.03` mmol/L per mmHg. The acid of the pair is represented by `0.03 * P_CO₂`, with the
apparent `pKa` value `6.1`; dissolved carbon dioxide and carbonic acid are not separated.
Both constants are taken as given; they refer to body temperature and blood and are not
derived here.

With hydrogen-ion concentration `h > 0` and apparent dissociation constant `Ka > 0` (in M, as
in `henderson_hasselbalch`), `pH = -log₁₀ h` and `6.1 = -log₁₀ Ka`, at equilibrium
`h * [HCO₃⁻] = Ka * (0.03 * P_CO₂)`: if `[HCO₃⁻] > 0` and `P_CO₂ > 0` then the pH equation
above holds. The page states only the positivity hypotheses; the equilibrium, pH and pKa
hypotheses formalize its Setting.

Sources: J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax (2022), Section 26.4
"Acid-Base Balance", https://openstax.org/books/anatomy-and-physiology-2e/pages/26-4-acid-base-balance,
"Buffer Systems in the Body"; T. Habib et al., "Mastering blood gas interpretation",
*South African Family Practice* 67(1) (2025), a6058, https://doi.org/10.4102/safp.v67i1.6058,
Equation 1; Nomenclature Committee of the IUBMB, *Enzyme Nomenclature*,
https://iubmb.qmul.ac.uk/enzyme/ (EC 4.2.1.1, carbonic anhydrase); E. E. Abali et al.,
*Lippincott Illustrated Reviews: Biochemistry*, 9th ed. (2025), Chapter 1, Section III.C. -/
public theorem blood_bicarbonate_buffer {HCO3 PCO2 pH h Ka : ℝ}
    (hHCO3 : 0 < HCO3) (hPCO2 : 0 < PCO2)
    (hh : 0 < h) (hKa : 0 < Ka)
    (hpH : pH = -Real.logb 10 h)
    (hpKa : (6.1 : ℝ) = -Real.logb 10 Ka)
    (heq : h * HCO3 = Ka * (0.03 * PCO2)) :
    pH = 6.1 + Real.logb 10 (HCO3 / (0.03 * PCO2)) :=
  (Domains.Biology.Biochemistry.HendersonHasselbalch.henderson_hasselbalch hKa hh hpH hpKa heq
    rfl (by linarith)).1 (by linarith) hHCO3

end Domains.Biology.Physiology.BloodBicarbonateBuffer
