/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves

/-!
# Linear waves and oscillations

The travelling wave `u(t, x) = A cos (k x - c k t)` solves the wave equation
`u_tt = c^2 u_xx`. The second time derivative is `-(c k)^2 u` and the
second space derivative is `-k^2 u`; the wave equation follows by
comparing them.

## i. Overview

The wave is the repository's plane-wave model
`planeWave A k omega x t = A * cos (k * x - omega * t)`
(`PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves.planeWave`) with `omega = c * k`, i.e.
`planeWave A k (c * k)`.
Derivatives are iterated `deriv` with the other variable held fixed. The
first-derivative helpers are stated as separate lemmas so the second
derivatives can be computed by rewriting the inner derivative. Zero
amplitude and zero wavenumber are allowed.

## ii. Key results

- `EarthScience.wave_second_deriv_time`: the second time derivative.
- `EarthScience.wave_second_deriv_space`: the second space derivative.
- `EarthScience.wave_travelling_solves`: `u_tt = c^2 u_xx`.

## iii. Table of contents

- A. First and second derivatives of the travelling wave

## iv. References

- `PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves.planeWave`, the
  plane-wave model.
- `deriv_cos` / `deriv_sin` (chain rule for `cos` and `sin`) in
  `Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean` (Mathlib).

## A. First and second derivatives of the travelling wave
-/

@[expose] public section

namespace EarthScience

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves (planeWave)

/-- First time derivative of the travelling wave `planeWave A k (c * k)`.
The wave travels towards increasing `x` at speed `c` for `c > 0` and
`k ≠ 0`; physically `c > 0` is the wave speed, and the identity holds
for all real inputs. -/
theorem wave_first_deriv_time (A k c x t : ℝ) :
    deriv (fun t' => planeWave A k (c * k) x t') t =
      A * (-Real.sin (k * x - c * k * t)) * (-(c * k)) := by
  unfold planeWave
  simp (disch := fun_prop) [deriv_cos]
  ring

/-- First space derivative of the travelling wave `planeWave A k (c * k)`.
The wave travels towards increasing `x` at speed `c` for `c > 0` and
`k ≠ 0`; physically `c > 0` is the wave speed, and the identity holds
for all real inputs. -/
theorem wave_first_deriv_space (A k c x t : ℝ) :
    deriv (fun x' => planeWave A k (c * k) x' t) x =
      A * (-Real.sin (k * x - c * k * t)) * k := by
  unfold planeWave
  simp (disch := fun_prop) [deriv_cos]
  ring

/-- Second time derivative of the travelling wave
`u(t, x) = planeWave A k (c * k) x t = A cos (k x - c k t)` at fixed `x`.
The wave travels towards increasing `x` at speed `c` for `c > 0` and
`k ≠ 0`; physically `c > 0` is the wave speed, and the identity holds
for all real inputs. -/
theorem wave_second_deriv_time (A k c x t : ℝ) :
    deriv (fun t => deriv (fun t' => planeWave A k (c * k) x t') t) t =
      -(c * k) ^ 2 * planeWave A k (c * k) x t := by
  simp_rw [wave_first_deriv_time]
  unfold planeWave
  simp (disch := fun_prop) [deriv_sin]
  ring

/-- Second space derivative of the travelling wave
`u(t, x) = planeWave A k (c * k) x t = A cos (k x - c k t)` at fixed `t`.
The wave travels towards increasing `x` at speed `c` for `c > 0` and
`k ≠ 0`; physically `c > 0` is the wave speed, and the identity holds
for all real inputs. -/
theorem wave_second_deriv_space (A k c x t : ℝ) :
    deriv (fun x => deriv (fun x' => planeWave A k (c * k) x' t) x) x =
      -(k ^ 2) * planeWave A k (c * k) x t := by
  simp_rw [wave_first_deriv_space]
  unfold planeWave
  simp (disch := fun_prop) [deriv_sin]
  ring

/-- The travelling wave `u(t, x) = planeWave A k (c * k) x t = A cos (k x - c k t)`
solves the wave equation `u_tt = c² u_xx`: the second time derivative equals
`c²` times the second space derivative. The wave travels towards
increasing `x` at speed `c` for `c > 0` and `k ≠ 0`; physically `c > 0`
is the wave speed, and the identity holds for all real inputs. -/
theorem wave_travelling_solves (A k c x t : ℝ) :
    deriv (fun t => deriv (fun t' => planeWave A k (c * k) x t') t) t =
      c ^ 2 * deriv (fun x => deriv (fun x' => planeWave A k (c * k) x' t) x) x := by
  rw [wave_second_deriv_time, wave_second_deriv_space]
  ring

end EarthScience
