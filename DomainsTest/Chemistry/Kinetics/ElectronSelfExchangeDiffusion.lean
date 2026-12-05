/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.ElectronSelfExchangeDiffusion
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Numerical checks for electron self-exchange diffusion

For positive parameters in the Fickian regime, the triple `(6, 2, 3)` gives `D_e = 18`.
Changing only the distance to `6` gives `72`. The inverse checks use exact real arithmetic.
Zero and negative distances test the polynomial extension, not additional physical regimes.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.ElectronSelfExchangeDiffusion

private theorem referenceCoefficient : electronDiffusionCoeff 6 2 3 = 18 := by
  norm_num [electronDiffusionCoeff]

private theorem doubledDistance : electronDiffusionCoeff 6 2 6 = 72 ∧
    electronDiffusionCoeff 6 2 6 = 4 * electronDiffusionCoeff 6 2 3 := by
  constructor <;> norm_num [electronDiffusionCoeff]

-- Invert a computed coefficient without assuming the quantity to be recovered.
private theorem recoverReferenceRate {k : ℝ} (hD : electronDiffusionCoeff k 2 3 = 18) : k = 6 := by
  have h := rate_eq_of_electronDiffusionCoeff hD.symm (by norm_num) (by norm_num)
  norm_num at h
  exact h

private theorem recoverReferenceConcentration {C : ℝ} (hD : electronDiffusionCoeff 6 C 3 = 18) :
    C = 2 := by
  have h := concentration_eq_of_electronDiffusionCoeff hD.symm (by norm_num) (by norm_num)
  norm_num at h
  exact h

private theorem recoverReferenceDistance {d : ℝ} (hd : 0 ≤ d)
    (hD : electronDiffusionCoeff 6 2 d = 18) : d = 3 := by
  have h := distance_eq_of_electronDiffusionCoeff hD.symm (by norm_num) (by norm_num) hd
  norm_num at h
  exact h

-- Zero is recoverable; without a sign restriction, both 3 and −3 give the same coefficient.
private theorem recoverZeroDistance {d : ℝ} (hd : 0 ≤ d) (hD : electronDiffusionCoeff 6 2 d = 0) :
    d = 0 := by
  simpa using distance_eq_of_electronDiffusionCoeff hD.symm (by norm_num) (by norm_num) hd

private theorem signedDistances :
    electronDiffusionCoeff 6 2 (-3) = electronDiffusionCoeff 6 2 3 := by
  norm_num [electronDiffusionCoeff]

end Domains.Chemistry.Kinetics.ElectronSelfExchangeDiffusion
