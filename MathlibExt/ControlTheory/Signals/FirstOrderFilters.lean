/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# First-order complementary filter responses

For a time constant $\tau>0$ and angular frequency $\omega$, the complex low-pass response is
$1/(1+i\omega\tau)$. Subtracting it from one gives the complementary high-pass response.
See Åström and Murray, *Feedback Systems*, 2nd ed., §9.6, Figure 9.14(a).
-/

@[expose] public section

namespace MathlibExt.ControlTheory

/-- The complex response of a first-order low-pass filter at dimensionless frequency
$x=\omega\tau$, the product of angular frequency and time constant. -/
noncomputable def firstOrderLowPass (x : ℝ) : ℂ :=
  1 / (1 + (x : ℂ) * Complex.I)

/-- The complementary high-pass response at dimensionless frequency $x=\omega\tau$. -/
noncomputable def firstOrderHighPass (x : ℝ) : ℂ := 1 - firstOrderLowPass x

end MathlibExt.ControlTheory
