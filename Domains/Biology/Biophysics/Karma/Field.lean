/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Voltage field of the spatially clamped Karma model

In dimensionless fast time the gate `n` is a parameter of the scalar voltage equation.
Gonzalez Herrero, Kuehn and Tsaneva-Atanasova, *Reduced Models of Cardiomyocytes Excitability:
Comparing Karma and FitzHugh–Nagumo* (2021), equations (3.1), (3.5) and (3.6),
<https://doi.org/10.1007/s11538-021-00898-0>.
-/

namespace Domains.Biology.Biophysics.Karma

/-- Dimensionless fast voltage field at current `I`, gate `n` and voltage `E`, with
`E* = 3/2` and `δ = 1/4` in equation (3.1) of Gonzalez Herrero et al. (2021).
The polynomial is defined at all real inputs and natural exponents `M`. -/
@[expose] public noncomputable def fastField (M : ℕ) (I n E : ℝ) : ℝ :=
  -E + 2 * (3 / 2 - n ^ M) * E ^ 2 * (1 - E / 4) + I

/-- At fixed dimensionless current and gate, the voltage derivative of the Karma field is
(3.6) of Gonzalez Herrero et al. (2021), including at zero voltage. -/
public theorem hasDerivAt_fastField_voltage (M : ℕ) (I n E : ℝ) :
    HasDerivAt (fastField M I n) (-1 + 2 * (3 / 2 - n ^ M) * (2 * E - 3 * E ^ 2 / 4)) E := by
  have hp := HasDerivAt.const_mul (2 * (3 / 2 - n ^ M)) (hasDerivAt_pow 2 E)
  have hq := HasDerivAt.sub (hasDerivAt_const E (1 : ℝ)) ((hasDerivAt_id E).div_const 4)
  have h := HasDerivAt.add_const I ((HasDerivAt.neg (hasDerivAt_id E)).add (hp.mul hq))
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq]
    ring

end Domains.Biology.Biophysics.Karma
