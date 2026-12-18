/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.IidMaximum
public import Mathlib.Probability.Distributions.Uniform

/-!
# Endpoint scaling of a uniform maximum

The general finite-sample law and moving-cutoff criterion are proved in
`MathlibExt.Probability.IidMaximum`. The target here specializes to uniform observations.

## References

* R. A. Davis, *Extreme Value Theory in Time Series Analysis*, lecture slides, Strasbourg,
  June 2008, <https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf>.
-/

@[expose] public section

universe u

open MeasureTheory ProbabilityTheory Filter Topology

namespace MathlibExt.Probability.IidMaximumWanted

/-- **Endpoint scaling of a uniform maximum.** Let `X 0, X 1, …` be mutually independent, each
uniformly distributed on `[0, 1]`, and let `M_n` be the maximum of the first `n` of them. For
every fixed `x ≤ 0`, `P(n (M_n - 1) ≤ x) → e^x` as `n → ∞`. (The term `n = 0` does not affect
the limit.)

Source: R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg slides, June
2008, slide 7, example 1 (uniform law, `a_n = 1/n`, `b_n = 1`),
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem_wanted uniform_maximum_endpoint_limit {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hunif : ∀ i, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P) (x : ℝ) (hx : x ≤ 0) :
    Tendsto (fun n : ℕ => P.real {ω | (n : ℝ) * ((⨆ i : Fin n, X i ω) - 1) ≤ x}) atTop
      (𝓝 (Real.exp x))

end MathlibExt.Probability.IidMaximumWanted
