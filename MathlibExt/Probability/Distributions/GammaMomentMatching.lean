/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma

/-!
# Gamma law fitted to a mean and variance

For a positive target mean $m$ and a positive target variance $v$, the gamma law fitted to
these moments has shape $m^2/v$ and rate $m/v$. Equivalently, its scale is $v/m$.

## References

* NIST/SEMATECH e-Handbook of Statistical Methods, §1.3.6.6.11, *Gamma Distribution*,
  method of moments for the two-parameter gamma law.
-/

@[expose] public section

namespace ProbabilityTheory

/-- **Gamma law fitted by moments.** For target mean $m>0$ and target variance $v>0$,
`gammaMeasureOfMoments m v` is the real gamma law with shape $m^2/v$ and rate $m/v$.
The definition is total, but the probability-law and moment statements require positive inputs.
The two-parameter fit is the one in the NIST/SEMATECH e-Handbook, §1.3.6.6.11, with
rate the reciprocal of its scale parameter. -/
noncomputable def gammaMeasureOfMoments (m v : ℝ) : MeasureTheory.Measure ℝ :=
  gammaMeasure (m ^ 2 / v) (m / v)

end ProbabilityTheory
