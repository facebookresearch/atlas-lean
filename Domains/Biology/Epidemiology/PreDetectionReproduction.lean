/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pre-detection reproduction ratio and the critical tracing probability

`WantedExt.Biology.PreDetectionReproductionWanted.preDetectionOffspring` clips offspring to
an infectious interval. `WantedExt.Biology.PreDetectionReproductionWanted.quarantinedOffspring`
also clips marked contacts to their quarantine age.

## Main results

`WantedExt.Biology.PreDetectionReproductionWanted.preDetectionReproduction_forwardTracing`
gives the residual-isolation decompositions and bounds. Under almost-sure quarantine by latent
age on marked contacts, it factors the expectation using independence and, when the expected
pre-detection offspring `R₀pre` is at least one, identifies the least tracing probability with
`Rpre p = 1` and the probabilities with `Rpre p < 1`.

Source: D. Klinkenberg, C. Fraser and H. Heesterbeek, “The effectiveness of contact tracing in
emerging epidemics”, PLoS ONE 1 (2006), e12, Introduction, The Model, and Single-step tracing
without delays, https://doi.org/10.1371/journal.pone.0000012.
-/

@[expose] public section

namespace WantedExt.Biology.PreDetectionReproductionWanted

open MeasureTheory ProbabilityTheory Set

noncomputable def preDetectionOffspring (β τlat τinf d : ℝ) : ℝ :=
  β * max 0 (min τinf d - τlat)

noncomputable def quarantinedOffspring (β τlat τinf d : ℝ) (traced : Bool)
    (q : ℝ) : ℝ :=
  if traced then preDetectionOffspring β τlat τinf (min d q)
  else preDetectionOffspring β τlat τinf d

private lemma offspring_bounds (β τlat τinf d : ℝ) (hβ : 0 ≤ β)
    (hτinf : τlat ≤ τinf) :
    0 ≤ preDetectionOffspring β τlat τinf d ∧
      preDetectionOffspring β τlat τinf d ≤ β * (τinf - τlat) := by
  constructor
  · exact mul_nonneg hβ (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_left
      (max_le (sub_nonneg.mpr hτinf) (sub_le_sub_right (min_le_left _ _) _)) hβ

private lemma offspring_mono (β τlat τinf : ℝ) (hβ : 0 ≤ β) :
    Monotone (preDetectionOffspring β τlat τinf) := by
  intro d e hde
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (sub_le_sub_right (min_le_min_left _ hde) _)) hβ

private lemma offspring_measurable {Ω : Type*} [MeasurableSpace Ω]
    (β τlat τinf : ℝ) {D : Ω → ℝ} (hD : Measurable D) :
    Measurable (fun ω => preDetectionOffspring β τlat τinf (D ω)) := by
  exact measurable_const.mul (measurable_const.max
    ((measurable_const.min hD).sub measurable_const))

private lemma quarantined_bounds (β τlat τinf d q : ℝ) (b : Bool) (hβ : 0 ≤ β) :
    0 ≤ quarantinedOffspring β τlat τinf d b q ∧
      quarantinedOffspring β τlat τinf d b q ≤ preDetectionOffspring β τlat τinf d := by
  cases b
  · exact ⟨mul_nonneg hβ (le_max_left _ _), le_rfl⟩
  · exact ⟨mul_nonneg hβ (le_max_left _ _), offspring_mono β τlat τinf hβ (min_le_left _ _)⟩

private lemma quarantined_measurable {Ω : Type*} [MeasurableSpace Ω]
    (β τlat τinf : ℝ) {D Q : Ω → ℝ} {C : Ω → Bool}
    (hD : Measurable D) (hC : Measurable C) (hQ : Measurable Q) :
    Measurable (fun ω => quarantinedOffspring β τlat τinf (D ω) (C ω) (Q ω)) := by
  exact (offspring_measurable β τlat τinf (hD.min hQ)).ite
    (hC (measurableSet_singleton true)) (offspring_measurable β τlat τinf hD)

private lemma offspring_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β τlat τinf : ℝ)
    (hβ : 0 ≤ β) (hτinf : τlat ≤ τinf) {D : Ω → ℝ} (hD : Measurable D) :
    Integrable (fun ω => preDetectionOffspring β τlat τinf (D ω)) μ := by
  exact (integrable_const (β * (τinf - τlat))).mono_nonneg
    (offspring_measurable β τlat τinf hD).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => (offspring_bounds β τlat τinf (D ω) hβ hτinf).1)
    (Filter.Eventually.of_forall fun ω => (offspring_bounds β τlat τinf (D ω) hβ hτinf).2)

private lemma residual_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (r c : ℝ) :
    (∫ ω, f ω + c * (r - f ω) ∂μ) =
      (∫ ω, f ω ∂μ) + c * (r - ∫ ω, f ω ∂μ) := by
  have hsub : Integrable (fun ω => r - f ω) μ := (integrable_const r).sub hf
  rw [integral_add hf (hsub.const_mul c), integral_const_mul]
  have heq : (∫ ω, r - f ω ∂μ) = (∫ _ : Ω, r ∂μ) - ∫ ω, f ω ∂μ :=
    integral_sub (integrable_const r) hf
  rw [heq]
  simp

private lemma critical_threshold (r : ℝ) (hr : 1 ≤ r) :
    IsLeast {p : ℝ | p ∈ Icc 0 1 ∧ (1 - p) * r = 1} (1 - 1 / r) ∧
      ∀ p : ℝ, (1 - p) * r < 1 ↔ 1 - 1 / r < p := by
  have hpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hcancel : (1 / r) * r = 1 := one_div_mul_cancel (ne_of_gt hpos)
  have hdiv : 0 ≤ 1 / r := div_nonneg zero_le_one (le_of_lt hpos)
  have hdivle : 1 / r ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hr)
  constructor
  · refine ⟨⟨⟨by linarith, by linarith⟩, by nlinarith⟩, ?_⟩
    intro p hp
    by_contra h
    have hm := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
    nlinarith [hp.2]
  · intro p
    constructor
    · intro hp
      by_contra h
      have hm := mul_le_mul_of_nonneg_right (le_of_not_gt h) (le_of_lt hpos)
      nlinarith
    · intro hp
      have hm := mul_lt_mul_of_pos_right hp hpos
      nlinarith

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
public theorem preDetectionReproduction_forwardTracing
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
    := by
  classical
  have _ := hτlat
  have _ := hc
  have _ := hDetection
  have _ := hContacts
  dsimp only
  let f := fun ω => preDetectionOffspring β τlat τinf (D ω)
  let g := fun p ω => quarantinedOffspring β τlat τinf (D ω) (C p 0 ω) (Q p ω)
  have hf : Integrable f μ := offspring_integrable μ β τlat τinf hβ hτinf hD
  have hg : ∀ p ∈ Icc (0 : ℝ) 1, Integrable (g p) μ := by
    intro p hp
    exact hf.mono_nonneg
      (quarantined_measurable β τlat τinf hD (hC p hp 0) (hQ p hp)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => (quarantined_bounds β τlat τinf (D ω) (Q p ω)
        (C p 0 ω) hβ).1)
      (Filter.Eventually.of_forall fun ω => (quarantined_bounds β τlat τinf (D ω) (Q p ω)
        (C p 0 ω) hβ).2)
  refine ⟨residual_integral μ hf _ c, ?_, ?_⟩
  · intro p hp
    have hres := residual_integral μ (hg p hp) (β * (τinf - τlat)) c
    refine ⟨integral_nonneg (fun ω => (quarantined_bounds β τlat τinf (D ω) (Q p ω)
      (C p 0 ω) hβ).1), integral_mono_ae (hg p hp) hf
      (Filter.Eventually.of_forall fun ω => (quarantined_bounds β τlat τinf (D ω) (Q p ω)
        (C p 0 ω) hβ).2), hres, ?_, ?_, ?_⟩
    · rw [hres]
      ring
    · intro hlt
      rw [hres, lt_div_iff₀ (sub_pos.mpr hlt)]
      constructor <;> intro h <;> nlinarith
    · simp
  · intro hq
    have hzero : ∀ p ∈ Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, C p 0 ω = true → g p ω = 0 := by
      intro p hp
      filter_upwards [hq p hp] with ω hω hmark
      have hage : min τinf (min (D ω) (Q p ω)) - τlat ≤ 0 := by
        have := min_le_right (D ω) (Q p ω)
        have := min_le_right τinf (min (D ω) (Q p ω))
        linarith [hω hmark]
      simp [g, quarantinedOffspring, hmark, preDetectionOffspring, max_eq_left hage]
    have hformula : ∀ p ∈ Icc (0 : ℝ) 1,
        (∫ ω, g p ω ∂μ) = (1 - p) * ∫ ω, f ω ∂μ := by
      intro p hp
      let w : Bool → ℝ := fun b => if b then 0 else 1
      have hw : Measurable w := measurable_of_finite w
      have hwm : Measurable (fun ω => w (C p 0 ω)) := hw.comp (hC p hp 0)
      have hi := (hIndependent p hp).comp hw (offspring_measurable β τlat τinf measurable_id)
      have heq : g p =ᵐ[μ] fun ω => w (C p 0 ω) * f ω := by
        filter_upwards [hzero p hp] with ω hω
        cases hb : C p 0 ω
        · simp [g, quarantinedOffspring, hb, w, f]
        · simp [hω hb, w]
      have hset : MeasurableSet {ω | C p 0 ω = true} :=
        hC p hp 0 (measurableSet_singleton true)
      have hwind : (fun ω => w (C p 0 ω)) =
          fun ω => 1 - ({ω | C p 0 ω = true}.indicator (1 : Ω → ℝ)) ω := by
        funext ω
        cases hb : C p 0 ω <;> simp [w, hb, Set.indicator]
      have hwint : (∫ ω, w (C p 0 ω) ∂μ) = 1 - p := by
        rw [hwind]
        have hsub : (∫ ω, (1 : ℝ) - ({ω | C p 0 ω = true}.indicator (1 : Ω → ℝ)) ω ∂μ) =
            (∫ _ : Ω, (1 : ℝ) ∂μ) - ∫ ω, ({ω | C p 0 ω = true}.indicator (1 : Ω → ℝ)) ω ∂μ :=
          integral_sub (integrable_const (1 : ℝ))
            ((integrable_const (1 : ℝ)).indicator hset)
        rw [hsub, integral_indicator_one hset]
        simp [Measure.real_def, hTrace p hp 0, ENNReal.toReal_ofReal hp.1]
      rw [integral_congr_ae heq]
      have hfactor : (∫ ω, w (C p 0 ω) * f ω ∂μ) =
          (∫ ω, w (C p 0 ω) ∂μ) * ∫ ω, f ω ∂μ :=
        hi.integral_fun_mul_eq_mul_integral hwm.aestronglyMeasurable hf.aestronglyMeasurable
      rw [hfactor, hwint]
    refine ⟨hzero, hformula, ?_⟩
    intro hr
    have ht := critical_threshold (∫ ω, f ω ∂μ) hr
    have hsets : {p : ℝ | p ∈ Icc 0 1 ∧ (∫ ω, g p ω ∂μ) = 1} =
        {p : ℝ | p ∈ Icc 0 1 ∧ (1 - p) * (∫ ω, f ω ∂μ) = 1} := by
      ext p
      constructor <;> rintro ⟨hp, h⟩
      · exact ⟨hp, (hformula p hp).symm.trans h⟩
      · exact ⟨hp, (hformula p hp).trans h⟩
    refine ⟨?_, ?_⟩
    · rw [hsets]
      exact ht.1
    · intro p hp
      rw [hformula p hp]
      exact ht.2 p

end WantedExt.Biology.PreDetectionReproductionWanted
