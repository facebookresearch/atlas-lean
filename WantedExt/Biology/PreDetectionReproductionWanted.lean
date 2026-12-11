/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic

/-! # Pre-detection reproduction ratio and the critical tracing probability -/

@[expose] public section

namespace WantedExt.Biology.PreDetectionReproductionWanted

open MeasureTheory ProbabilityTheory Set

noncomputable def preDetectionOffspring (β τlat τinf d : ℝ) : ℝ :=
  β * max 0 (min τinf d - τlat)

noncomputable def quarantinedOffspring (β τlat τinf d : ℝ) (traced : Bool)
    (q : ℝ) : ℝ :=
  if traced then preDetectionOffspring β τlat τinf (min d q)
  else preDetectionOffspring β τlat τinf d

/-- **Critical probability for ideal forward tracing with independent contact marks**

On a probability space, let $D$ be measurable with mean-one gamma law (positive shape equal to
rate), or equal to one almost surely. Let the rate be $β ≥ 0$ and the finite infectious interval
run from $a$ to $b$, where $0 ≤ a ≤ b$. For each tracing probability $p ∈ [0,1]$, contacts have
mutually independent measurable Boolean marks with success probability $p$. The representative
mark (index zero) is independent of $D$. Its quarantine age $Q_p$ is measurable.

Write $R_0=β(b-a)$. At age $d$, pre-removal offspring are $β\max(0,\min(b,d)-a)$.
Their expectation at $d=D$ is $R_0^{\rm pre}$. For $R_{\rm pre}(p)$ use $d=\min(D,Q_p)$ for a
marked representative and $d=D$ otherwise. Then $0≤R_{\rm pre}(p)≤R_0^{\rm pre}$.
With residual fraction $c∈[0,1]$, the total means retain this fraction of the remaining offspring:
$R=R_0^{\rm pre}+c(R_0-R_0^{\rm pre})$ and $R_q=R_{\rm pre}(p)+c(R_0-R_{\rm pre}(p))$.
Thus $R_q=(1-c)R_{\rm pre}(p)+cR_0$. For $c<1$, $R_q<1$ iff $R_{\rm pre}(p)<(1-cR_0)/(1-c)$;
at $c=0$ this is $R_{\rm pre}(p)<1$.

Suppose that for each $p$ a marked representative is quarantined by age $a$ almost surely.
Its pre-removal offspring are then zero almost surely on that event, and
$R_{\rm pre}(p)=(1-p)R_0^{\rm pre}$. If $R_0^{\rm pre}≥1$, the least probability in $[0,1]$
with $R_{\rm pre}(p)=1$ is $p^*=1-1/R_0^{\rm pre}$; strict control holds exactly for $p>p^*$
under complete isolation.

Source: D. Klinkenberg, C. Fraser and H. Heesterbeek, “The effectiveness of contact tracing in
emerging epidemics”, PLoS ONE 1 (2006), e12, Introduction, The Model, and Single-step tracing
without delays, https://doi.org/10.1371/journal.pone.0000012. The paper gives the decomposition
and the ideal forward-tracing formula. It does not give the corrected strict inequality above
as printed: that form rearranges its displayed decomposition. Its threshold analysis assumes
pre-detection reproduction strictly above one; the equality case here is algebraic. -/
public theorem_wanted preDetectionReproduction_forwardTracing
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β τlat τinf c : ℝ) (hβ : 0 ≤ β) (hτlat : 0 ≤ τlat)
    (hτinf : τlat ≤ τinf) (hc : c ∈ Icc 0 1)
    (D : Ω → ℝ) (hD : Measurable D)
    (hDetection : (∃ α : ℝ, 0 < α ∧ μ.map D = gammaMeasure α α) ∨
      (∀ᵐ ω ∂μ, D ω = 1))
    (C : ℝ → ℕ → Ω → Bool)
    (hC : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i, Measurable (C p i))
    (hTrace : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i,
      μ {ω | C p i ω = true} = ENNReal.ofReal p)
    (hContacts : ∀ p ∈ Icc (0 : ℝ) 1, iIndepFun (C p) μ)
    (hIndependent : ∀ p ∈ Icc (0 : ℝ) 1, IndepFun (C p 0) D μ)
    (Q : ℝ → Ω → ℝ)
    (hQ : ∀ p ∈ Icc (0 : ℝ) 1, Measurable (Q p)) :
    let R₀ := β * (τinf - τlat)
    let R₀pre := ∫ ω, preDetectionOffspring β τlat τinf (D ω) ∂μ
    let Rpre := fun p : ℝ =>
      ∫ ω, quarantinedOffspring β τlat τinf (D ω) (C p 0 ω) (Q p ω) ∂μ
    let R := fun k : ℝ => ∫ ω,
      preDetectionOffspring β τlat τinf (D ω) +
        k * (R₀ - preDetectionOffspring β τlat τinf (D ω)) ∂μ
    let Rq := fun (p k : ℝ) => ∫ ω,
      quarantinedOffspring β τlat τinf (D ω) (C p 0 ω) (Q p ω) +
        k * (R₀ - quarantinedOffspring β τlat τinf (D ω) (C p 0 ω) (Q p ω)) ∂μ
    let pStar := 1 - 1 / R₀pre
    R c = R₀pre + c * (R₀ - R₀pre) ∧
    (∀ p ∈ Icc (0 : ℝ) 1,
      0 ≤ Rpre p ∧ Rpre p ≤ R₀pre ∧
      Rq p c = Rpre p + c * (R₀ - Rpre p) ∧
      Rq p c = (1 - c) * Rpre p + c * R₀ ∧
      (c < 1 → (Rq p c < 1 ↔ Rpre p < (1 - c * R₀) / (1 - c))) ∧
      (Rq p 0 < 1 ↔ Rpre p < 1)) ∧
    ((∀ p ∈ Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, C p 0 ω = true → Q p ω ≤ τlat) →
      (∀ p ∈ Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, C p 0 ω = true →
        quarantinedOffspring β τlat τinf (D ω) (C p 0 ω) (Q p ω) = 0) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, Rpre p = (1 - p) * R₀pre) ∧
      (1 ≤ R₀pre →
        IsLeast {p : ℝ | p ∈ Icc 0 1 ∧ Rpre p = 1} pStar ∧
        ∀ p ∈ Icc (0 : ℝ) 1, Rpre p < 1 ↔ pStar < p))

end WantedExt.Biology.PreDetectionReproductionWanted
