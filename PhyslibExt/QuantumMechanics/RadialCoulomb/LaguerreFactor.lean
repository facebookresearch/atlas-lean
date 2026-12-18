/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibAlpha.Mathematics.SpecialFunctions.Laguerre

/-!
# Laguerre factor of a radial Coulomb state

## i. Overview

We use a level index starting at zero and keep the polynomial variable unscaled. Physlib's
`PhyslibAlpha.laguerre` supplies the finite sum with its factorial and binomial coefficients.

## ii. Key results

- `RadialCoulomb.laguerreFactor` selects the two Laguerre indices from the state.
- `RadialCoulomb.laguerreFactor_coeff_zero` gives the normalization at the origin.

## iii. Table of contents

- A. State indices and normalization

## iv. References

- [G. Teschl, *Mathematical Methods in Quantum Mechanics*
  (2nd ed., §10.4, pp. 267–268, (10.59)–(10.61) and (10.66))][teschl2014quantum].
-/

@[expose] public section

namespace RadialCoulomb

open Polynomial

/-! ## A. State indices and normalization -/

/-- For natural numbers `ℓ ≤ n`, set `s = n - ℓ` and `k = 2 * ℓ + 1`. The radial Coulomb
state has Laguerre factor `L_s^(k)` in the real polynomial ring, with terms
`((-1)^i / i!) * choose (s + k) (s - i) * X^i` summed from `i = 0` through `s`.
The bound on `ℓ` restricts the state indices even though natural subtraction is total.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*
(2nd ed., §10.4, pp. 267–268, (10.59)–(10.61) and (10.66))][teschl2014quantum]. -/
noncomputable def laguerreFactor (n ℓ : ℕ) (_h : ℓ ≤ n) : ℝ[X] :=
  PhyslibAlpha.laguerre (n - ℓ) (2 * ℓ + 1)

/-- For natural numbers `ℓ ≤ n`, the constant coefficient of the radial Laguerre factor is
`choose (s + k) s`, where `s = n - ℓ` and `k = 2 * ℓ + 1`.

Source: Derived here from the normalization in [G. Teschl, *Mathematical Methods in Quantum
Mechanics* (2nd ed., §10.4, p. 268, (10.61) and (10.66))][teschl2014quantum]. -/
@[simp] lemma laguerreFactor_coeff_zero (n ℓ : ℕ) (h : ℓ ≤ n) :
    (laguerreFactor n ℓ h).coeff 0 = ((n - ℓ + (2 * ℓ + 1)).choose (n - ℓ) : ℝ) := by
  rw [coeff_zero_eq_eval_zero]
  exact PhyslibAlpha.eval_laguerre_zero

end RadialCoulomb
