/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Equation of state of the ultra-relativistic electron gas

The pressure of a fully degenerate, ultra-relativistic ideal electron gas scales as `ρ^(4/3)`.

## i. Overview

Each momentum state has two electron spin states. At zero temperature all states up to the
Fermi momentum are occupied. In the ultra-relativistic approximation the speed in the pressure
integral is `c`, so the integral reduces to integrating `p³` up to that momentum.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.ultraRelativisticPressure` evaluates the integral at
  `pF = ℏ (3π²ρ/m)^(1/3)` and identifies the pressure coefficient, with `m = μₑ mᵤ`.

## iii. Table of contents

- A. Pressure from the Fermi momentum

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), Eqs. (3.36)–(3.37).
- S. Chandrasekhar, [*The Maximum Mass of Ideal White Dwarfs*](https://doi.org/10.1086/143324)
  (1931), Eqs. (2)–(4).

## A. Pressure from the Fermi momentum
-/

@[expose] public section

open Real
open PhyslibExt.Astrophysics.WhiteDwarf

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- Let `ℏ, c, m > 0` and `ρ ≥ 0`, with `m` the mass per electron. The kinetic pressure
`8πc/(3(2πℏ)³) ∫₀^{p_F} p³ dp` of a cold ultra-relativistic electron gas with two spin states
and Fermi momentum `p_F = ℏ(3π²ρ/m)^(1/3)` equals `electronPressureCoeff (ℏc) m * ρ^(4/3)`,
where `electronPressureCoeff (ℏc) m = (3π²)^(1/3) ℏc / (4 m^(4/3))`. -/
theorem ultraRelativisticPressure {ℏ c m ρ : ℝ} (hℏ : 0 < ℏ) (hc : 0 < c) (hm : 0 < m)
    (hρ : 0 ≤ ρ) :
    (8 * π * c / (3 * (2 * π * ℏ) ^ 3)) *
      (∫ p in (0 : ℝ)..ℏ * (3 * π ^ 2 * (ρ / m)) ^ (1 / 3 : ℝ), p ^ 3) =
      electronPressureCoeff (ℏ * c) m * ρ ^ (4 / 3 : ℝ) := by
  rw [integral_pow]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
    sub_zero]
  rw [mul_pow ℏ _ 4, ← Real.rpow_mul_natCast (by positivity)]
  norm_num only [Nat.cast_ofNat, show (1 / 3 : ℝ) * 4 = 4 / 3 by norm_num]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hρ hm.le,
    show ((3 * π ^ 2) ^ (4 / 3 : ℝ)) = (3 * π ^ 2) ^ (1 / 3 : ℝ) * (3 * π ^ 2) by
      rw [← Real.rpow_add_one (by positivity : (3 * π ^ 2 : ℝ) ≠ 0)]; norm_num]
  unfold electronPressureCoeff
  field_simp
  ring

end PhyslibExt.Astrophysics.WhiteDwarf

end
