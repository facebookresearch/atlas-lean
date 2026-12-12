/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Maxima of independent, identically distributed samples

Target statements about the maximum `M_n` of `n` independent real random variables with a
common distribution function `F`: its exact law `F ^ n`, the moving-cutoff criterion
`P(M_n ≤ t_n) → e^{-τ} ↔ n (1 - F t_n) → τ`, and the endpoint limit `e^x` of `n (M_n - 1)`
for uniform observations on `[0, 1]`.

## References

* R. A. Davis, *Extreme Value Theory in Time Series Analysis*, lecture slides, Strasbourg,
  June 2008, <https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf>.
* M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes*, preprint 1987
  no. 5, Institute of Mathematical Statistics, University of Copenhagen,
  <https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1987/preprint_1987_-_no_5_leadbetter__m.r.__rootz_n__holger_-_extremal_theory_for_stochastic_processes.pdf>.
-/

@[expose] public section

universe u

open MeasureTheory ProbabilityTheory Filter Topology

namespace MathlibExt.Probability.IidMaximumWanted

/-- **The exact law of a sample maximum.** Let `X 1, …, X n` (indexed by `Fin n`, `n ≥ 1`) be
mutually independent real random variables, each with the distribution of the first, so they
share the distribution function `F t = P(X₁ ≤ t)`. For the maximum `M_n = ⨆ i, X i` and every
real `t`, `P(M_n ≤ t) = F t ^ n`. Consequently, for a centering `b` and a scale `a > 0`,
`P((M_n - b) / a ≤ x) = F (b + a x) ^ n` for every real `x`.

Source: R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg slides, June
2008, slides 4–5 (“Classical Extreme Value Theory” and “Extremal Types Theorem”),
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem_wanted iid_maximum_cdf {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P) :
    (∀ t : ℝ, P.real {ω | ⨆ i, X i ω ≤ t} = P.real {ω | X ⟨0, hn⟩ ω ≤ t} ^ n) ∧
      ∀ (b a : ℝ), 0 < a → ∀ x : ℝ,
        P.real {ω | ((⨆ i, X i ω) - b) / a ≤ x} = P.real {ω | X ⟨0, hn⟩ ω ≤ b + a * x} ^ n

/-- **A moving cutoff for an IID maximum.** Let `X 0, X 1, …` be mutually independent real
random variables, each with the distribution of `X 0`, whose distribution function is
`F t = P(X 0 ≤ t)`, and let `M_n` be the maximum of the first `n` of them. For every sequence of
real cutoffs `t n` and every finite `τ ≥ 0`, `P(M_n ≤ t n) → e^{-τ}` if and only if
`n (1 - F (t n)) → τ`. (The term `n = 0`, an empty maximum, does not affect either limit.)

Source: M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes*,
preprint 1987 no. 5, Institute of Mathematical Statistics, University of Copenhagen, §1.2,
Lemma 1.2.2, equations (1.2.2)–(1.2.3); R. A. Davis, *Extreme Value Theory in Time Series
Analysis*, Strasbourg slides, June 2008, slide 4,
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem_wanted iid_maximum_tendsto_exp_neg_iff {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (t : ℕ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    Tendsto (fun n : ℕ => P.real {ω | ⨆ i : Fin n, X i ω ≤ t n}) atTop (𝓝 (Real.exp (-τ))) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - P.real {ω | X 0 ω ≤ t n})) atTop (𝓝 τ)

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
