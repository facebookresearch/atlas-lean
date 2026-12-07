/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# One-stage kinetic proofreading error fraction

`OneStageSteady` describes the steady-state equation of scheme [1] for one substrate.
With equal positive association rates, positive dissociation and product formation rates,
and positive free site concentration, `oneStage_errorFraction` computes the product flux
ratio from the two steady-state equations. Positivity ensures nonzero denominators, and
cross multiplication gives the ratio.

Source: J. J. Hopfield, "Kinetic proofreading: a new mechanism for reducing errors in
biosynthetic processes requiring high specificity", Proc. Natl. Acad. Sci. USA 71 (1974)
4135–4139, Eqs. [1]–[3].
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.KineticProofreadingWanted

/-- The steady-state equations of scheme [1] for one substrate: with free site concentration
`c`, the complex `Sc` (concentration `x`) is formed at rate `k' c` and lost at rate
`(k + W) x`. -/
def OneStageSteady (kOn kOff W c x : ℝ) : Prop :=
  kOn * c - (kOff + W) * x = 0

/-- **One-stage error fraction** (Hopfield 1974, Eqs. [1]–[3]). Let all rates
`k'_C = k'_D = k' > 0`, `k_C, k_D, W > 0` and the free site concentration `c > 0`, and let `x_C`,
`x_D` satisfy the steady-state equations of scheme [1]. Then the product flux ratio is
`W x_D / (W x_C) = (W + k_C) / (W + k_D)`.

Source: Hopfield (1974), Eq. [3]. -/
public theorem oneStage_errorFraction (kOn kC kD W c xC xD : ℝ) (hkOn : 0 < kOn) (hkC : 0 < kC)
    (hkD : 0 < kD) (hW : 0 < W) (hc : 0 < c) (hC : OneStageSteady kOn kC W c xC)
    (hD : OneStageSteady kOn kD W c xD) :
    W * xD / (W * xC) = (W + kC) / (W + kD)
    := by
  have hC' : kOn * c = (kC + W) * xC := sub_eq_zero.mp hC
  have hD' : kOn * c = (kD + W) * xD := sub_eq_zero.mp hD
  have hxC : 0 < xC :=
    (mul_pos_iff_of_pos_left (add_pos hkC hW)).mp (hC' ▸ mul_pos hkOn hc)
  apply (div_eq_div_iff (mul_ne_zero hW.ne' hxC.ne') (add_pos hW hkD).ne').2
  calc
    W * xD * (W + kD) = W * ((kD + W) * xD) := by
      rw [add_comm W kD, mul_assoc, mul_comm xD]
    _ = W * (kOn * c) := by rw [← hD']
    _ = (W + kC) * (W * xC) := by
      rw [hC', add_comm kC W, mul_left_comm W]

end WantedExt.Biology.Biophysics.KineticProofreadingWanted
