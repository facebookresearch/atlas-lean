/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Domains.Biology.Biochemistry.HendersonHasselbalch

/-!
# Buffer capacity of one acid–base pair

The buffer capacity is the slope of the titration curve `B(pH) = C * α(pH)`,
largest at `pH = pKa` where it equals `ln 10 * C / 4`.
-/

@[expose] public section

namespace WantedExt.Biology.BufferCapacityWanted

/-- Base taken up per litre, counted from the fully protonated form: `C * α(p)` where
`α(p) = 1 / (1 + 10 ^ (pKa - p))` is the deprotonated fraction. Water ions are left out. -/
noncomputable def titrationCurve (C pKa p : ℝ) : ℝ :=
  C * (1 / (1 + (10 : ℝ) ^ (pKa - p)))

/-- Buffer capacity: the slope `dB/d pH` of the titration curve. -/
noncomputable def bufferCapacity (C pKa p : ℝ) : ℝ :=
  deriv (titrationCurve C pKa) p

/-- **Buffer capacity of one acid–base pair** (Bellelli, *Physiol. Rep.* 13(9) (2025), e70333,
Section 2 and note to Table 1, https://doi.org/10.14814/phy2.70333; Flowers et al.,
*Chemistry 2e*, OpenStax (2019), Section 14.6,
https://openstax.org/books/chemistry-2e/pages/14-6-buffers; Abali et al.,
*LIR Biochemistry*, 9th ed. (2025), Chapter 1, Section III.B). With `C`, `Ka`, `h`,
`pH`, `pKa`, `HA`, `A` as in the Henderson–Hasselbalch equation, let
`B(p) = C / (1 + 10 ^ (pKa - p))` and `β(p) = dB/dp`. Then
`β(pH) = ln 10 * C * (A / C) * (1 - A / C) = ln 10 * C * Ka * h / (Ka + h)^2`;
`β` is largest at `pKa`, where it equals `ln 10 * C / 4`, and `pH = pKa` gives `HA = A`.
Here `ln` is `Real.log`, `log₁₀` is `Real.logb 10` and `10 ^ x` is `Real.rpow`. -/
public theorem_wanted buffer_capacity_one_pair {Ka h HA A C pH pKa : ℝ} (hKa : 0 < Ka)
    (hh : 0 < h) (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka)
    (heq : h * A = Ka * HA) (hC : HA + A = C) (hC₀ : 0 < C) :
    bufferCapacity C pKa pH = Real.log 10 * C * (A / C) * (1 - A / C) ∧
      bufferCapacity C pKa pH = Real.log 10 * C * Ka * h / (Ka + h) ^ 2 ∧
      (∀ p : ℝ, bufferCapacity C pKa p ≤ bufferCapacity C pKa pKa) ∧
      bufferCapacity C pKa pKa = Real.log 10 * C / 4 ∧
      (pH = pKa → HA = A)

end WantedExt.Biology.BufferCapacityWanted
