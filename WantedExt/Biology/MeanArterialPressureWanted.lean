/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Mean arterial pressure -/

@[expose] public section

namespace WantedExt.Biology.MeanArterialPressureWanted

/-- Mean arterial pressure (mmHg) for a continuous pressure trace `p : ℝ → ℝ`
(in mmHg), periodic with period `T > 0`. The systolic pressure `SBP` and diastolic
pressure `DBP` are the attained maximum and minimum of `p` over the cycle `[0, T]`.
The mean gives equal weight to equal time intervals: it is
`(1 / T) * ∫ t in 0..T, p t`, with time and `T` measured in the same unit.
Continuity ensures interval integrability; no additional integrability assumption
is imposed. Continuity and periodicity specify the model used here.

Sources: Factors Regulating Arterial Pressure, Cardiac Output and Peripheral
Resistance, Chapter 3, §3.1.B, "The Mean Arterial Pressure",
http://www.columbia.edu/~kj3/Chapter3.htm; J. G. Betts et al., Anatomy and
Physiology 2e, OpenStax, 2022, §20.2, "Systemic Blood Pressure", "Pulse Pressure"
and "Mean Arterial Pressure",
https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance. -/
public def_wanted meanArterialPressure
    (p : ℝ → ℝ) (T SBP DBP : ℝ) (hT : 0 < T)
    (hcontinuous : Continuous p) (hperiodic : Function.Periodic p T)
    (hSBP : IsGreatest (p '' Set.Icc 0 T) SBP)
    (hDBP : IsLeast (p '' Set.Icc 0 T) DBP) :
    { MAP : ℝ // MAP = (1 / T) * ∫ t in 0..T, p t }

end WantedExt.Biology.MeanArterialPressureWanted
