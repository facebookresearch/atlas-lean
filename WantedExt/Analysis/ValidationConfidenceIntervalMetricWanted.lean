/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.StatisticalTreatment
public import PhyslibExt.Numerical.ValidationConfidenceInterval

@[expose] public section

namespace PhyslibExt.ValidationConfidenceInterval

open Filter MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteProbability (sampleMean)
open Chemistry.StatisticalTreatment (sampleStdDev tInterval)
open scoped Topology

/-- **Coverage of the confidence-interval validation metric, as a statement.**
Confidence-interval validation metric at one operating condition. For a fixed deterministic
prediction `model` and the first `n ≥ 2` experimental measurements, the estimated error is
`model - sampleMean x` and the true error is `model - μ`, where `μ` is the population mean.
The interval is centered at the estimate with half-width `t * sampleStdDev x / √n`, using the
upper `α/2` Student t critical point with `n - 1` degrees of freedom, for `0 < α < 1`.
It is the reflection of the chemistry t-interval and has the same coverage event.

For i.i.d. measurements with finite, positive variance its coverage tends to `1 - α`.
For the nondegenerate normal model, coverage is exactly `1 - α` at every `n ≥ 2`;
both endpoint events have probability zero, so strict and closed intervals have equal coverage.
The source's 90 percent interval is the instance `α = 1 / 10`.

The model prediction is treated as exact after solution verification. Experimental bias is
included in the referent `μ`; the metric does not detect it or decide adequacy for an intended
use. The displayed half-width expresses symmetry and the `s / √n` scale, without asserting
monotonicity of the intervals across realized samples.

Source: W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and
Experiment: Validation Metrics*, SAND2005-4302 (2005), §4.1.1–4.1.2, equations (7), (9),
(14), and (15); *Journal of Computational Physics* 217(1) (2006), 5–36,
doi:10.1016/j.jcp.2006.03.037. <https://www.osti.gov/servlets/purl/876365> -/
theorem_wanted validationInterval_metric_spec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (model : ℝ) (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := ∫ z, X 0 z ∂P
    (∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ),
      let t := cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)
      let s := sampleStdDev x
      let e := model - sampleMean x
      let w := t * s / Real.sqrt (n : ℝ)
      validationErrorEstimate model x = e ∧
      validationInterval model x t = Set.Icc (e - w) (e + w) ∧
      validationInterval model x t =
        (fun y : ℝ => model - y) '' tInterval (sampleMean x) s n t ∧
      (model - μ ∈ validationInterval model x t ↔
        μ ∈ tInterval (sampleMean x) s n t)) ∧
    (∀ (v : NNReal) (hv : v ≠ 0) (hNormal : HasLaw (X 0) (gaussianReal μ v) P)
      (n : ℕ) (hn : 2 ≤ n),
      let t := cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)
      P.real {ω | model - μ ∈
        validationInterval model (fun i : Fin n => X i ω) t} = 1 - α ∧
      P {ω |
        let x := fun i : Fin n => X i ω
        let e := validationErrorEstimate model x
        let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
        model - μ = e - w ∨ model - μ = e + w} = 0 ∧
      P.real {ω |
        let x := fun i : Fin n => X i ω
        let e := validationErrorEstimate model x
        let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
        model - μ ∈ Set.Ioo (e - w) (e + w)} = 1 - α) ∧
    Tendsto (fun n : ℕ => P.real {ω | model - μ ∈
      validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α))

end PhyslibExt.ValidationConfidenceInterval
