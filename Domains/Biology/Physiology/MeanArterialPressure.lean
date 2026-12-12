/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mean arterial pressure

The mean arterial pressure `WantedExt.Biology.MeanArterialPressureWanted.meanArterialPressure` of
a periodic pressure trace: its time average `(1 / T) * ∫ t in 0..T, p t` over one cycle, bundled
with that formula. The declaration keeps the full name under which it was stated as a wanted
definition, so its page stays linked.
-/

@[expose] public section

namespace WantedExt.Biology.MeanArterialPressureWanted

/-- Mean arterial pressure (mmHg) for a continuous pressure trace `p : ℝ → ℝ`
(in mmHg), periodic with period `T > 0`. The systolic pressure `SBP` and diastolic
pressure `DBP` are the attained maximum and minimum of `p` over the cycle `[0, T]`.
The mean gives equal weight to equal time intervals: it is
`(1 / T) * ∫ t in 0..T, p t`, with time and `T` measured in the same unit.
Continuity ensures interval integrability; no additional integrability assumption
is imposed. Continuity and periodicity specify the model used here.

Source: J. G. Betts et al., Anatomy and Physiology 2e, OpenStax, 2022, §20.2,
"Pulse Pressure" and "Mean Arterial Pressure" (mean arterial pressure as the average
arterial pressure, and its approximation `DBP + (SBP - DBP) / 3`),
https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance.
Time average: L. Y. H. Tien, W. H. Morgan, S. J. Cringle and D.-Y. Yu, "Optimal Calculation of
Mean Pressure From Pulse Pressure", Am J Hypertens 36(6) (2023) 297–305, doi:10.1093/ajh/hpad026,
Abstract. -/
@[nolint unusedArguments]
noncomputable def meanArterialPressure
    (p : ℝ → ℝ) (T SBP DBP : ℝ) (hT : 0 < T)
    (hcontinuous : Continuous p) (hperiodic : Function.Periodic p T)
    (hSBP : IsGreatest (p '' Set.Icc 0 T) SBP)
    (hDBP : IsLeast (p '' Set.Icc 0 T) DBP) :
    { MAP : ℝ // MAP = (1 / T) * ∫ t in 0..T, p t } :=
  ⟨(1 / T) * ∫ t in 0..T, p t, rfl⟩

end WantedExt.Biology.MeanArterialPressureWanted
