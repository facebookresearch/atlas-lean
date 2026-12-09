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

/-- Symptom-based isolation and single-step contact tracing give the stated
reproduction decompositions `R = R₀pre + c * (R₀ - R₀pre)` and
`Rq p c = Rpre p + c * (R₀ - Rpre p) = (1 - c) * Rpre p + c * R₀`.
For `c < 1`, `Rq p c < 1 ↔ Rpre p < (1 - c * R₀) / (1 - c)`;
for `c = 0`, effectiveness is exactly `Rpre p < 1`. If every traced
infectee is quarantined by the end of its latent period, its pre-quarantine
transmission is zero and `Rpre p = (1 - p) * R₀pre`.

The individual-level model has constant nonnegative infection rate `β` and
finite times `0 ≤ τlat ≤ τinf`. Its measurable detection time `D` has gamma
shape and rate both `α > 0` (mean one), or is almost surely one for fixed
detection. Measurable Boolean contact marks `C p i` are independent across
contacts, have success probability `p ∈ [0,1]`, and are independent of the
representative infectee's detection time. Index zero is the representative
contact. `Q p` is its measurable quarantine time; an untraced infectee keeps
its symptom-based detection time. Reproduction is expected lifetime offspring
at the indicated constant rate, with residual factor `c ∈ [0,1]` after removal.

Under the early-quarantine hypothesis, when `R₀pre ≥ 1`,
`1 - 1 / R₀pre` is the least probability in `[0,1]` giving
`Rpre p = 1`; strict effectiveness under complete isolation requires a strictly
larger probability. The domain condition is necessary: for `0 < R₀pre < 1`
the displayed critical value is negative. Fixed detection is a separate deterministic case,
not an infinite real gamma shape. Quarantine at the latent endpoint also gives
zero transmission, since a single endpoint contributes no infectious duration.

Source: D. Klinkenberg, C. Fraser and H. Heesterbeek, "The effectiveness of
contact tracing in emerging epidemics", PLoS ONE 1 (2006), e12, sections
"Introduction", "The Model" and "Single-step tracing without delays",
https://doi.org/10.1371/journal.pone.0000012. -/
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
