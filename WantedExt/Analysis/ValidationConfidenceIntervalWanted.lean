/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Numerical.ValidationConfidenceInterval

/-!
# Asymptotic coverage of the validation confidence interval

The finite-sample normal law is proved in `PhyslibExt.Numerical.ValidationConfidenceInterval`.
For i.i.d. samples, normal or not, with finite, positive variance, the desired limit uses the
first `n` observations, the actual sample standard deviation, and the actual Student t critical
point for that `n`. Neither a known population scale nor a normal critical point is substituted.

## References

* W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and
  Experiment: Validation Metrics*, SAND2005-4302, §4.1.1–4.1.2.
-/

@[expose] public section

namespace PhyslibExt.ValidationConfidenceInterval

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- For an i.i.d. sequence of measurements with finite, positive variance, the coverage probability
of the validation interval for the fixed prediction minus the population mean tends to `1 - α`
for `0 < α < 1`. The interval uses the first `n` observations and the upper `α/2` Student t
critical point for `n - 1` degrees of freedom; values with `n < 2` do not affect the limit. -/
theorem_wanted validationInterval_coverage_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (model : ℝ) (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => P.real {ω | model - (∫ z, X 0 z ∂P) ∈
      validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α))

end PhyslibExt.ValidationConfidenceInterval
