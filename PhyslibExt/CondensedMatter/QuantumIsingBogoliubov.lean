/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingFourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Tactic.Module

/-!
# Bogoliubov operators of the quantum Ising chain

## i. Overview

The operators act on the original finite-qubit computational basis. Each pair
of opposite Fourier momenta admits a canonical mixing of annihilation and
creation. Half of the argument of its complex band vector supplies normalized
coefficients, including zero energy and the negative-real-axis chart.

## ii. Main results

* `mixing_normalization`: the Bogoliubov coefficients are normalized.
* `energy_cos_coordinate`, `energy_sin_coordinate`: the coefficients recover
  both coordinates of the physical band vector, without nonzero hypotheses.

## iii. Table of contents

* A. Physical band energy and normalized mixing coefficients.
* B. Actual Fourier-mode Bogoliubov operators.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (48)–(64), pp. 14–15)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingBogoliubov

open QuantumIsingJordanWigner QuantumIsingFourier

variable {N : ℕ} [NeZero N]

/-! ## A. Physical band energy and normalized mixing coefficients -/

/-- The physical band vector, valid for arbitrary real coupling and field. -/
noncomputable def bandVector (J h : ℝ) (odd : Bool) (k : ZMod N) : ℂ :=
  (2 * (h - J * (modePhase odd k).re) : ℝ) +
    (2 * J * (modePhase odd k).im : ℝ) * Complex.I

/-- The nonnegative Bogoliubov energy of an actual Fourier mode.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (55), p. 15)][mbeng2024quantumIsing]. -/
noncomputable def bandEnergy (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  ‖bandVector J h odd k‖

/-- The real annihilation coefficient in the half-argument chart. -/
noncomputable def mixingCos (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  Real.cos ((bandVector J h odd k).arg / 2)

/-- The real coefficient of the imaginary creation amplitude. -/
noncomputable def mixingSin (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  Real.sin ((bandVector J h odd k).arg / 2)

/-- Normalization holds at every band vector, including zero. -/
theorem mixing_normalization (J h : ℝ) (odd : Bool) (k : ZMod N) :
    mixingCos J h odd k ^ 2 + mixingSin J h odd k ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- The energy recovers the diagonal coordinate without excluding a singular chart. -/
theorem energy_cos_coordinate (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k *
      (mixingCos J h odd k ^ 2 - mixingSin J h odd k ^ 2) =
        (bandVector J h odd k).re := by
  let w := bandVector J h odd k
  change ‖w‖ * (Real.cos (w.arg / 2) ^ 2 - Real.sin (w.arg / 2) ^ 2) = w.re
  calc
    _ = ‖w‖ * Real.cos w.arg := by
      congr 1
      have ha : w.arg = w.arg / 2 + w.arg / 2 := by ring
      rw [ha, Real.cos_add]
      ring
    _ = _ := Complex.norm_mul_cos_arg w

/-- The energy recovers the pairing coordinate, also at zero energy. -/
theorem energy_sin_coordinate (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k * (2 * mixingCos J h odd k * mixingSin J h odd k) =
      (bandVector J h odd k).im := by
  let w := bandVector J h odd k
  change ‖w‖ * (2 * Real.cos (w.arg / 2) * Real.sin (w.arg / 2)) = w.im
  calc
    _ = ‖w‖ * Real.sin w.arg := by
      congr 1
      have ha : w.arg = w.arg / 2 + w.arg / 2 := by ring
      rw [ha, Real.sin_add]
      ring
    _ = _ := Complex.norm_mul_sin_arg w

/-- The physical band energy is nonnegative, including degenerate modes. -/
theorem bandEnergy_nonneg (J h : ℝ) (odd : Bool) (k : ZMod N) :
    0 ≤ bandEnergy J h odd k := norm_nonneg _

/-! ## B. Actual Fourier-mode Bogoliubov operators -/

/-- The first canonical operator of an opposite-momentum pair on the original qubit space. -/
noncomputable def bogoliubovAnnihilation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    Operator N :=
  (mixingCos J h odd k : ℂ) • fourierAnnihilation (boundaryTwist N odd) k -
    (Complex.I * (mixingSin J h odd k : ℂ)) •
      fourierCreation (boundaryTwist N odd) (partner odd k)

/-- The second canonical operator, using the same coefficients for the chosen pair. -/
noncomputable def bogoliubovPartner (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  (mixingCos J h odd k : ℂ) •
    fourierAnnihilation (boundaryTwist N odd) (partner odd k) +
    (Complex.I * (mixingSin J h odd k : ℂ)) • fourierCreation (boundaryTwist N odd) k

end PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
