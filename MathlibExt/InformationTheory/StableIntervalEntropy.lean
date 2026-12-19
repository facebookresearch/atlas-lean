/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.Distributions.Laplace

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace InformationTheory

noncomputable section

private def outside (b x : ℝ) : ℝ := max (|x|-b) 0

private def flat (b c : ℝ) : ℝ → ℝ :=
  (Icc (-b) b).indicator (fun _ => c)

private lemma flat_int (b c : ℝ) : Integrable (flat b c) := by
  unfold flat
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact integrableOn_const (by simp [Real.volume_Icc])

private lemma flat_mass {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ x : ℝ, flat b c x) = (2*b)*c := by
  unfold flat
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
    Real.volume_real_Icc_of_le (show -b ≤ b by linarith)]
  ring

-- A flat reference on the interval plus a Laplace bump at each endpoint.
-- The extra halves of the bumps are harmless; their full integrals are known.
private def major (b s x : ℝ) : ℝ :=
  flat b 1 x + (2*s)*(laplacePDFReal b s x + laplacePDFReal (-b) s x)

private lemma bump_int (m : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (laplacePDFReal m s) :=
  Integrable.of_integral_ne_zero (by rw [integral_laplacePDFReal hs m]; norm_num)

private lemma major_int (b : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (major b s) :=
  (flat_int b 1).add (((bump_int b hs).add (bump_int (-b) hs)).const_mul (2*s))

private lemma major_mass {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (∫ x : ℝ, major b s x) = 2*b+4*s := by
  unfold major
  have hsum : Integrable (fun x => laplacePDFReal b s x + laplacePDFReal (-b) s x) :=
    (bump_int b hs).add (bump_int (-b) hs)
  have hmul : Integrable (fun x => 2*s * (laplacePDFReal b s x + laplacePDFReal (-b) s x)) :=
    hsum.const_mul _
  rw [integral_add (flat_int b 1) hmul,
    integral_const_mul, integral_add (bump_int b hs) (bump_int (-b) hs),
    integral_laplacePDFReal hs b, integral_laplacePDFReal hs (-b), flat_mass hb]
  ring

private lemma major_lower {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (x : ℝ) :
    exp (-(outside b x)/s) ≤ major b s x := by
  have bump (m : ℝ) :
      (2*s)*laplacePDFReal m s x = exp (-|x-m|/s) := by
    unfold laplacePDFReal
    field_simp [hs.ne']
  unfold major
  rw [mul_add, bump, bump]
  by_cases hx : x ∈ Icc (-b) b
  · have hout : outside b x = 0 :=
      max_eq_right (sub_nonpos.mpr (abs_le.mpr hx))
    rw [hout, neg_zero, zero_div, exp_zero]
    simp only [flat, indicator_of_mem hx]
    linarith only [exp_pos (-|x-b|/s), exp_pos (-|x-(-b)|/s)]
  · simp only [flat, indicator_of_notMem hx, zero_add]
    by_cases hlo : x < -b
    · have hout : outside b x = |x-(-b)| := by
        rw [outside, abs_of_nonpos (show x ≤ 0 by linarith),
          max_eq_left (show 0 ≤ -x-b by linarith),
          abs_of_nonpos (show x-(-b) ≤ 0 by linarith)]
        ring
      rw [hout]
      linarith only [exp_pos (-|x-b|/s)]
    · have hhi : b < x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt hlo, h⟩)
      have hout : outside b x = |x-b| := by
        rw [outside, abs_of_nonneg (show 0 ≤ x by linarith),
          max_eq_left (sub_nonneg.mpr hhi.le), abs_of_nonneg (sub_nonneg.mpr hhi.le)]
      rw [hout]
      linarith only [exp_pos (-|x-(-b)|/s)]

private def values (b η : ℝ) : Set ℝ :=
  {h | ∃ f : ℝ → ℝ,
    (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
    Integrable (fun x => f x * log (f x)) ∧
    Integrable (fun x => f x * outside b x) ∧
    (∫ x, f x * outside b x) ≤ η ∧
    h = -(∫ x, f x * log (f x))}

private lemma uniform_value {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η) :
    log (2*b) ∈ values b η := by
  let c : ℝ := (2*b)⁻¹
  let f := flat b c
  have hc : 0 < c := by dsimp [c]; positivity
  have hmass : (2*b)*c = 1 := by
    dsimp only [c]
    exact mul_inv_cancel₀ (by positivity)
  have hnon (x : ℝ) : 0 ≤ f x := by
    by_cases hx : x ∈ Icc (-b) b <;> simp [f, flat, hx, hc.le]
  have hlog : (fun x => f x * log (f x)) = flat b (c * log c) := by
    funext x
    by_cases hx : x ∈ Icc (-b) b <;> simp [f, flat, hx]
  have hcost : (fun x => f x * outside b x) = fun _ : ℝ => (0:ℝ) := by
    funext x
    by_cases hx : x ∈ Icc (-b) b
    · have hzero : outside b x = 0 := max_eq_right (sub_nonpos.mpr (abs_le.mpr hx))
      simp [hzero]
    · simp [f, flat, hx]
  refine ⟨f, hnon, flat_int _ _, (flat_mass hb c).trans hmass, ?_, ?_, ?_, ?_⟩
  · rw [hlog]
    exact flat_int _ _
  · rw [hcost]
    simp
  · simpa only [hcost, integral_zero] using hη
  · rw [hlog, flat_mass hb, ← mul_assoc, hmass, one_mul]
    change log (2*b) = -log ((2*b)⁻¹)
    rw [log_inv,neg_neg]

private lemma upper_value {b η s h : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hh : h ∈ values b η) : h ≤ log (2*b+4*s) + η/s := by
  rcases hh with ⟨f, hf₀, hf, hf₁, hent, hcost, hbudget, rfl⟩
  let Z := 2*b+4*s
  have hZ : 0 < Z := by dsimp [Z]; positivity
  let q := fun x => major b s x / Z
  have hq : Integrable q := (major_int b hs).div_const Z
  have hq₁ : (∫ x, q x) = 1 := by
    dsimp only [q]
    rw [integral_div, major_mass hb hs]
    exact div_self hZ.ne'
  have hpt (x : ℝ) :
      -(f x * log (f x)) ≤
        (f x * log Z + (f x * outside b x)/s) + (q x - f x) := by
    let t := exp (-(outside b x)/s) / Z
    have ht : 0 < t := div_pos (exp_pos _) hZ
    have htq : t ≤ q x :=
      div_le_div_of_nonneg_right (major_lower hb hs x) hZ.le
    rcases eq_or_lt_of_le (hf₀ x) with hz | hp
    · rw [← hz]
      simpa using ht.le.trans htq
    · have htan := mul_le_mul_of_nonneg_left
          (log_le_sub_one_of_pos (div_pos ht hp)) hp.le
      have hlogt : log t = -(outside b x)/s - log Z := by
        rw [show t = exp (-(outside b x)/s) / Z from rfl,
          log_div (exp_pos _).ne' hZ.ne', log_exp]
      have hcancel : f x * (t / f x - 1) = t - f x := by
        field_simp [hp.ne']
      rw [log_div ht.ne' hp.ne', hlogt, hcancel] at htan
      have hh : f x * (-(outside b x)/s - log Z - log (f x)) =
          -(f x * outside b x/s) - f x*log Z - f x*log (f x) := by ring
      rw [hh] at htan;linarith only [htan,htq]
  have hu := (hf.mul_const (log Z)).add (hcost.div_const s)
  have hu' : Integrable (fun x => f x * log Z + (f x * outside b x)/s) := hu
  have hqf : Integrable (fun x => q x-f x) := hq.sub hf
  have hi := integral_mono hent.neg (hu'.add hqf) hpt
  change (∫ x, -(f x * log (f x))) ≤
    ∫ x, (f x * log Z + (f x * outside b x)/s) + (q x - f x) at hi
  rw [integral_neg, integral_add hu' hqf,
    integral_add (hf.mul_const _) (hcost.div_const _),
    integral_sub hq hf, integral_mul_const, integral_div, hf₁, hq₁,
    one_mul, sub_self, add_zero] at hi
  exact hi.trans (add_le_add_right (div_le_div_of_nonneg_right hbudget hs.le) _)

/-- **Differential entropy under small leakage from an interval.**
Fix $b>0$ and write $d(x)=\max(|x|-b,0)$ for the distance from $x$ to $[-b,b]$.
For $\eta\in\mathbb R$, let $E(\eta)$ be the set of entropies $-\int f\log f$ (natural
logarithm, so in nats) of the functions $f:\mathbb R\to\mathbb R$ that are nonnegative,
Lebesgue integrable with $\int f=1$, with $f\log f$ and $f\,d$ Lebesgue integrable, and
with $\int f\,d\le\eta$. For every $\eta\ge0$, the value $\log(2b)$ lies in $E(\eta)$,
and every element of $E(\eta)$ is at most $\log(2b+4s)+\eta/s$ for each $s>0$.
Moreover $\sup E(\eta)$ tends to $\log(2b)$ as $\eta$ decreases to $0$ through positive
values.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Part I, Exercise I.6, p. 175, asks for entropy stability of an interval-bounded
variable plus centered noise with small variance. The distance-budget
formulation for densities with integrable entropy and the explicit bound
in terms of the auxiliary scale are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem stable_interval_entropy {b : ℝ} (hb : 0 < b) :
    let E := fun η : ℝ => {h : ℝ | ∃ f : ℝ → ℝ,
      (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
      Integrable (fun x => f x * log (f x)) ∧
      Integrable (fun x => f x * max (|x|-b) 0) ∧
      (∫ x, f x * max (|x|-b) 0) ≤ η ∧
      h = -(∫ x, f x * log (f x))}
    (∀ η : ℝ, 0 ≤ η → log (2*b) ∈ E η ∧
      ∀ s : ℝ, 0 < s → ∀ h ∈ E η, h ≤ log (2*b+4*s) + η/s) ∧
    Tendsto (fun η => sSup (E η)) (𝓝[>] 0) (𝓝 (log (2*b))) := by
  change (∀ η : ℝ, 0 ≤ η → log (2*b) ∈ values b η ∧
      ∀ s : ℝ, 0 < s → ∀ h ∈ values b η, h ≤ log (2*b+4*s) + η/s) ∧
    Tendsto (fun η => sSup (values b η)) (𝓝[>] 0) (𝓝 (log (2*b)))
  refine ⟨fun _ hη => ⟨uniform_value hb hη, fun _ hs _ hh => upper_value hb hs hh⟩, ?_⟩
  have hcont : ContinuousAt
      (fun η : ℝ => log (2*b + 4*sqrt η) + sqrt η) 0 := by
    apply ContinuousAt.add
    · apply ContinuousAt.log
      · fun_prop
      · simp only [sqrt_zero, mul_zero, add_zero]
        positivity
    · exact continuous_sqrt.continuousAt
  have hlim : Tendsto (fun η : ℝ => log (2*b+4*sqrt η) + sqrt η)
      (𝓝[>] 0) (𝓝 (log (2*b))) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    apply le_csSup _ (uniform_value hb hη.le)
    exact ⟨log (2*b+4*1) + η/1, fun _ hh => upper_value hb zero_lt_one hh⟩
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hs := sqrt_pos.mpr hη
    have hd : η / sqrt η = sqrt η := (div_eq_iff hs.ne').2 (by
      nlinarith only [sq_sqrt hη.le])
    apply csSup_le ⟨log (2*b), uniform_value hb hη.le⟩
    intro h hh
    simpa only [hd] using upper_value hb hs hh

end
end InformationTheory
