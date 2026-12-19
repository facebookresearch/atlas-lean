/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Four-element inertial Windkessel model

The Stergiopulos–Westerhof–Westerhof four-element Windkessel adds the total arterial inertance,
in parallel with the aortic characteristic impedance, to the three-element Windkessel
(`IsFourElementWindkessel`).

Source: N. Stergiopulos, B. E. Westerhof and N. Westerhof, "Total arterial inertance as the
fourth element of the Windkessel model", American Journal of Physiology-Heart and Circulatory
Physiology 276(1) (1999), H81–H88, https://doi.org/10.1152/ajpheart.1999.276.1.H81.
-/

@[expose] public section

namespace MathlibExt.Biology.Physiology.Windkessel

open Set

/-- The Stergiopulos–Westerhof–Westerhof four-element inertial Windkessel. For a peripheral
resistance `R > 0`, a total arterial compliance `C > 0`, an aortic characteristic impedance
`Z_c > 0`, a total arterial inertance `L > 0` and a continuous arterial inflow `Q` on `[0, ∞)`,
the inflow splits across the parallel inertance–impedance branch, with flow `Q_L` through the
inertance and `Q - Q_L` through `Z_c`, before entering the parallel resistance–compliance chamber
at pressure `P_c`. The functions `Q_L`, `P_c` and the arterial pressure `P` satisfy the model
when, at every time `t ≥ 0`, with derivatives taken within `[0, ∞)`,
`L Q_L' = Z_c (Q - Q_L)`, `C P_c' + P_c / R = Q` and `P = P_c + Z_c (Q - Q_L)`.

Sources: N. Stergiopulos, B. E. Westerhof and N. Westerhof, "Total arterial inertance as the
fourth element of the Windkessel model", American Journal of Physiology-Heart and Circulatory
Physiology 276(1) (1999), H81–H88, https://doi.org/10.1152/ajpheart.1999.276.1.H81;
N. Westerhof, J.-W. Lankhaar and B. E. Westerhof, "The arterial Windkessel", Medical &
Biological Engineering & Computing 47(2) (2009), 131–141, Section 2,
https://doi.org/10.1007/s11517-008-0359-2. -/
def IsFourElementWindkessel (R C Z_c L : ℝ) (Q Q_L P_c P : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ dQ_L dP_c : ℝ,
    HasDerivWithinAt Q_L dQ_L (Ici 0) t ∧ HasDerivWithinAt P_c dP_c (Ici 0) t ∧
    L * dQ_L = Z_c * (Q t - Q_L t) ∧ C * dP_c + P_c t / R = Q t ∧
    P t = P_c t + Z_c * (Q t - Q_L t)

end MathlibExt.Biology.Physiology.Windkessel
