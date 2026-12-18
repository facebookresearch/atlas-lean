/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RandomFitnessGenerations
public import MathlibExt.Probability.StableDistribution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics

/-!
# Poisson point-process limit of the first generation

This file proves Theorem 3 of Durrett, Foo, Leder, Mayberry and Michor for the model of
`Domains.Biology.CancerGenomics.RandomFitnessGenerations`: type-`0` cells number `V₀ e^{λ₀ t}`
with `λ₀ = a₀ - d₀ > 0`, type-`0` cells produce type-`1` mutants at rate `u₁`, and each mutation
adds to the birth rate an increment with a measurable density `g` such that `0 ≤ g ≤ G` on
`[0, b]`, `g` is continuous at `b` from the left and `g(b) > 0`. Write `α = λ₀ / (λ₀ + b)`,
`S(t) = firstScale a₀ d₀ b t` and `A = poissonConst (g b) a₀ λ₀ b · u₁ · V₀`.

## Main results

* `WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted.firstGeneration_poisson_limit`:
  the expected number `firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n | z < S(t) n}` of
  first-generation clones whose rescaled size exceeds `z > 0` tends to `A z^{-α}`, and every law
  `V₁` to which `S(t) Z₁(t)` converges in distribution has, for `θ ≥ 0`, the Laplace transform
  `exp(-∫ (1 - e^{-θ z}) dμ(z))` of the sum of the points of a Poisson process with mean measure
  `μ = poissonMeanMeasure A α`.

## Proof outline

Summing a weight `h(n) ∈ [0, 1]` against the masses of `firstClusterIntensity` exchanges with
the integrals over the mutation time and the fitness increment (Fubini's theorem and dominated
convergence), which gives `u₁ V₀ ∫_0^b g(x) e^{λ₀ t} ∫_0^t e^{-λ₀ r} Φ(x, r) dr dx` for a kernel
`Φ` in Kendall's closed form: the tail `P(X_r > N)` with `N = ⌊z / S(t)⌋₊` for the first
statement, and `E[1 - w^{X_r}]` with `w = e^{-θ S(t)}` for the Laplace transform. After the
substitutions `v = σ(t) e^{-(λ₀ + x) r}` (with `σ(t) S(t) → z` and `σ(t) S(t) → θ⁻¹`
respectively) and `x = b - y / t`, dominated convergence (a Laplace method at `x = b`) gives the
limits `A z^{-α}` and `A Γ(1 - α) θ^α`; the second uses
`∫_0^∞ v^{α - 1} p / (1 + p v) dv = p^{1 - α} Γ(α) Γ(1 - α)` (Tonelli's theorem).

The Laplace transform of `compoundPoissonLaw η` at `w` is `exp(-∫ (1 - w^n) dη(n))`, and
Tonelli's theorem with `μ(y, ∞) = A y^{-α}` gives `∫ (1 - e^{-θ z}) dμ(z) = A Γ(1 - α) θ^α`. A
limit in distribution of laws of `S(t) n` lives on `[0, ∞)`, so testing the convergence against
the bounded continuous function `v ↦ e^{-θ max(v, 0)}` identifies the Laplace transform of `V₁`.

## References

* R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
  progression with random fitness values*, Theoretical Population Biology 78 (2010), 54–66,
  <https://doi.org/10.1016/j.tpb.2010.05.001>; arXiv:1003.1927 (numbering of the preprint):
  Section 1.1 (Theorems 2–4 and Eq. (1.1)), Section 3 (proofs of Theorems 2 and 3) and Section 4
  (proof of Theorem 4).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open MathlibExt.Probability.StableDistribution
open MathlibExt.Probability.LinearBirthDeath

namespace WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted

/-! ### Kendall's law in closed form -/

/- Kendall's law is jointly measurable in the birth rate and the time. -/
private theorem measurable_prob (d : ℝ) (n : ℕ) :
    Measurable fun q : ℝ × ℝ => prob q.1 d q.2 n := by
  have hs : MeasurableSet {q : ℝ × ℝ | q.1 = d} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hα : Measurable fun q : ℝ × ℝ => extinctionProb q.1 d q.2 := by
    unfold extinctionProb
    exact Measurable.ite hs (by fun_prop) (by fun_prop)
  have hβ : Measurable fun q : ℝ × ℝ => geomRatio q.1 d q.2 := by
    unfold geomRatio
    exact Measurable.ite hs (by fun_prop) (by fun_prop)
  rcases n with _ | n
  · exact hα
  · simp only [prob]
    fun_prop

/- Kendall's probabilities are at most `1`. -/
private theorem prob_le_one {a d r : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : 0 ≤ r) (n : ℕ) :
    prob a d r n ≤ 1 :=
  le_hasSum (hasSum_prob ha hd hr) n fun m _ => prob_nonneg ha hd hr m

/- The tail `P(X r > N) = (1 - α r) (β r) ^ N` of Kendall's law, for `0 ≤ d < a`. -/
private theorem hasSum_tail {a d r : ℝ} (hd : 0 ≤ d) (hda : d < a) (hr : 0 ≤ r) (N : ℕ) :
    HasSum (fun n => (if N < n then (1 : ℝ) else 0) * prob a d r n)
      ((1 - extinctionProb a d r) * geomRatio a d r ^ N) := by
  have ha : 0 ≤ a := hd.trans hda.le
  have hE : 1 ≤ exp ((a - d) * r) := one_le_exp (mul_nonneg (by linarith) hr)
  have hD : 0 < a * exp ((a - d) * r) - d := by nlinarith
  have h1 : 1 - geomRatio a d r = (a - d) / (a * exp ((a - d) * r) - d) :=
    one_sub_geomRatio_of_ne ha hr hda.ne'
  have hq0 : 0 < (a - d) / (a * exp ((a - d) * r) - d) := div_pos (by linarith) hD
  have hq1 : (a - d) / (a * exp ((a - d) * r) - d) ≤ 1 := (div_le_one hD).2 (by nlinarith)
  have hβ1 : geomRatio a d r < 1 := by linarith
  have hβ0 : 0 ≤ geomRatio a d r := by linarith
  have hg := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_left
    ((1 - extinctionProb a d r) * (1 - geomRatio a d r) * geomRatio a d r ^ N)
  refine (hasSum_nat_add_iff' (N + 1)).1 ?_
  have hz : ∑ i ∈ Finset.range (N + 1), (if N < i then (1 : ℝ) else 0) * prob a d r i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have : ¬ N < i := by have := Finset.mem_range.1 hi; omega
      simp [this]
  rw [hz, sub_zero]
  convert hg using 1
  · funext n
    rw [show n + (N + 1) = n + N + 1 by omega]
    have : N < n + N + 1 := by omega
    simp only [this, ↓reduceIte, one_mul, prob]
    rw [pow_add]
    ring
  · have hne : 1 - geomRatio a d r ≠ 0 := by linarith
    field_simp

/- `E[1 - w ^ X r]` in closed form, for `0 ≤ d < a` and `0 ≤ w ≤ 1`. -/
private theorem hasSum_laplace {a d r w : ℝ} (hd : 0 ≤ d) (hda : d < a) (hr : 0 ≤ r)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    HasSum (fun n => (1 - w ^ n) * prob a d r n)
      ((a - d) * exp ((a - d) * r) * (1 - w) /
        (a * (1 - w) * exp ((a - d) * r) + a * w - d)) := by
  have ha : 0 ≤ a := hd.trans hda.le
  have h := (hasSum_prob ha hd hr).sub
    (hasSum_prob_mul_pow_of_ne ha hd hr hda.ne' (by rw [abs_of_nonneg hw0]; exact hw1))
  convert h using 1
  · funext n
    ring
  · ring

/-! ### The clone-size intensity as an integral over the mutation parameters -/

/- After `s = t - r`, `∫_0^t e^{λ s} c φ(t - s) ds = c e^{λ t} ∫_0^t e^{-λ r} φ(r) dr`. -/
private theorem integral_exp_mul_comp_sub {l t c : ℝ} (φ : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..t, exp (l * s) * c * φ (t - s) =
      c * (exp (l * t) * ∫ r in (0 : ℝ)..t, exp (-(l * r)) * φ r) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun r => exp (l * (t - r)) * c * φ r) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext r
  rw [show l * (t - r) = l * t + -(l * r) by ring, exp_add]
  ring

/- Summing a weight `h n ∈ [0, 1]` against the masses of `firstClusterIntensity` exchanges with
the integrals over the mutation time and the fitness increment. -/
private theorem hasSum_cluster {V₀ a₀ d₀ u₁ b G t : ℝ} {g : ℝ → ℝ} (hd₀ : 0 ≤ d₀)
    (hda : d₀ < a₀) (hb : 0 < b) (ht : 0 ≤ t) (hgm : Measurable g)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) {h : ℕ → ℝ} (h0 : ∀ n, 0 ≤ h n)
    (h1 : ∀ n, h n ≤ 1) {Φ : ℝ → ℝ → ℝ} (hΦm : Measurable fun p : ℝ × ℝ => Φ p.1 p.2)
    (hΦ : ∀ x ∈ Icc 0 b, ∀ r ∈ Icc 0 t,
      HasSum (fun n => h n * prob (a₀ + x) d₀ r n) (Φ x r)) :
    HasSum (fun n => h n * (u₁ * V₀ * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n))
      (u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * (exp ((a₀ - d₀) * t) *
        ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * Φ x r)) ∧
    IntervalIntegrable (fun x => g x * (exp ((a₀ - d₀) * t) *
        ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * Φ x r)) volume 0 b := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc 0 b) with hν
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  have hl : 0 < a₀ - d₀ := by linarith
  have hae : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 b := by
    rw [hμ, hν, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  set F : ℕ → ℝ × ℝ → ℝ := fun n p =>
    exp ((a₀ - d₀) * p.1) * g p.2 * prob (a₀ + p.2) d₀ (t - p.1) n with hF
  have hFm : ∀ n, Measurable (F n) := fun n => by
    have h2 := (measurable_prob d₀ n).comp (f := fun p : ℝ × ℝ => (a₀ + p.2, t - p.1))
      (by fun_prop)
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ => exp ((a₀ - d₀) * p.1) * g p.2).mul h2)
  have hFb : ∀ n, ∀ᵐ p ∂(μ.prod ν), 0 ≤ F n p ∧ F n p ≤ exp ((a₀ - d₀) * t) * G := by
    intro n
    filter_upwards [hae] with p hp
    obtain ⟨⟨hs0, hst⟩, ⟨hx0, hxb⟩⟩ := hp
    obtain ⟨g0, gG⟩ := hg p.2 ⟨hx0, hxb⟩
    have ha : 0 ≤ a₀ + p.2 := by linarith
    have hr : 0 ≤ t - p.1 := by linarith
    have hp0 := prob_nonneg ha hd₀ hr n
    have hp1 := prob_le_one ha hd₀ hr n
    have he : exp ((a₀ - d₀) * p.1) ≤ exp ((a₀ - d₀) * t) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left hst hl.le)
    refine ⟨by simp only [hF]; positivity, ?_⟩
    simp only [hF]
    calc exp ((a₀ - d₀) * p.1) * g p.2 * prob (a₀ + p.2) d₀ (t - p.1) n
        ≤ exp ((a₀ - d₀) * t) * G * 1 :=
          mul_le_mul (mul_le_mul he gG g0 (exp_pos _).le) hp1 hp0 (by positivity)
      _ = exp ((a₀ - d₀) * t) * G := mul_one _
  have hFi : ∀ n, Integrable (F n) (μ.prod ν) := fun n =>
    Integrable.mono' (integrable_const (exp ((a₀ - d₀) * t) * G))
      (hFm n).aestronglyMeasurable (by
        filter_upwards [hFb n] with p hp
        rw [Real.norm_of_nonneg hp.1]
        exact hp.2)
  -- the summed integrand
  set f : ℝ × ℝ → ℝ := fun p => exp ((a₀ - d₀) * p.1) * g p.2 * Φ p.2 (t - p.1) with hf
  have hfm : Measurable f := by
    have h2 := hΦm.comp (f := fun p : ℝ × ℝ => (p.2, t - p.1)) (by fun_prop)
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ => exp ((a₀ - d₀) * p.1) * g p.2).mul h2)
  have hΦb : ∀ x ∈ Icc 0 b, ∀ r ∈ Icc 0 t, 0 ≤ Φ x r ∧ Φ x r ≤ 1 := by
    intro x hx r hr
    have ha : 0 ≤ a₀ + x := by linarith [hx.1]
    have hs := hΦ x hx r hr
    refine ⟨hs.nonneg fun n => mul_nonneg (h0 n) (prob_nonneg ha hd₀ hr.1 n), ?_⟩
    exact hasSum_le (fun n => by
      have := prob_nonneg ha hd₀ hr.1 n
      nlinarith [h1 n]) hs (hasSum_prob ha hd₀ hr.1)
  have hlim : ∀ᵐ p ∂(μ.prod ν), HasSum (fun n => h n * F n p) (f p) := by
    filter_upwards [hae] with p hp
    have hr : t - p.1 ∈ Icc 0 t := ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    convert (hΦ p.2 hp.2 (t - p.1) hr).mul_left (exp ((a₀ - d₀) * p.1) * g p.2) using 1
    funext n
    simp only [hF]
    ring
  have hfi : Integrable f (μ.prod ν) :=
    Integrable.mono' (integrable_const (exp ((a₀ - d₀) * t) * G)) hfm.aestronglyMeasurable (by
      filter_upwards [hae] with p hp
      obtain ⟨⟨hs0, hst⟩, ⟨hx0, hxb⟩⟩ := hp
      obtain ⟨g0, gG⟩ := hg p.2 ⟨hx0, hxb⟩
      obtain ⟨hΦ0, hΦ1⟩ := hΦb p.2 ⟨hx0, hxb⟩ (t - p.1) ⟨by linarith, by linarith⟩
      have he : exp ((a₀ - d₀) * p.1) ≤ exp ((a₀ - d₀) * t) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left hst hl.le)
      have h0' : 0 ≤ f p := by simp only [hf]; positivity
      rw [Real.norm_of_nonneg h0']
      simp only [hf]
      calc exp ((a₀ - d₀) * p.1) * g p.2 * Φ p.2 (t - p.1)
          ≤ exp ((a₀ - d₀) * t) * G * 1 :=
            mul_le_mul (mul_le_mul he gG g0 (exp_pos _).le) hΦ1 hΦ0 (by positivity)
        _ = exp ((a₀ - d₀) * t) * G := mul_one _)
  have hsum : HasSum (fun n => ∫ p, h n * F n p ∂(μ.prod ν)) (∫ p, f p ∂(μ.prod ν)) := by
    refine hasSum_integral_of_dominated_convergence (fun n p => h n * F n p)
      (fun n => ((hFm n).const_mul _).aestronglyMeasurable) (fun n => ?_) ?_ ?_ hlim
    · filter_upwards [hFb n] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg (h0 n) hp.1)]
    · filter_upwards [hlim] with p hp
      exact hp.summable
    · refine hfi.congr ?_
      filter_upwards [hlim] with p hp
      exact hp.tsum_eq.symm
  -- the inner integral in the time variable
  have hinner : ∀ x, ∫ s, f (s, x) ∂μ = g x * (exp ((a₀ - d₀) * t) *
      ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * Φ x r) := by
    intro x
    rw [hμ, ← intervalIntegral.integral_of_le ht]
    simp only [hf]
    exact integral_exp_mul_comp_sub (fun r => Φ x r)
  refine ⟨?_, ?_⟩
  · have e1 : ∀ n, ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n = ∫ p, F n p ∂(μ.prod ν) := by
      intro n
      rw [integral_prod _ (hFi n), intervalIntegral.integral_of_le ht]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [hF]
      rw [intervalIntegral.integral_of_le hb.le]
    have e2 : ∫ x in (0 : ℝ)..b, g x * (exp ((a₀ - d₀) * t) *
        ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * Φ x r) = ∫ p, f p ∂(μ.prod ν) := by
      rw [integral_prod_symm _ hfi, intervalIntegral.integral_of_le hb.le]
      exact integral_congr_ae (Eventually.of_forall fun x => (hinner x).symm)
    rw [e2]
    convert hsum.mul_left (u₁ * V₀) using 1
    funext n
    rw [e1, integral_const_mul]
    ring
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact hfi.integral_prod_right.congr (Eventually.of_forall fun x => hinner x)

/-! ### The Laplace transform of a compound Poisson law -/

/- `∫ w ^ n d(compoundPoissonLaw η) = exp (-(η ℕ - ∫ w ^ n dη))` for a finite intensity `η`
on `ℕ` with masses `c n` and `0 ≤ w ≤ 1`. -/
private theorem integral_pow_compoundPoissonLaw {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc : Summable c) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∫ n, w ^ n ∂(compoundPoissonLaw
        (Measure.sum fun n => ENNReal.ofReal (c n) • Measure.dirac n)) =
      exp (-(∑' n, c n - ∑' n, w ^ n * c n)) := by
  set η : Measure ℕ := Measure.sum fun n => ENNReal.ofReal (c n) • Measure.dirac n with hη
  have hlin : ∀ F : ℕ → ENNReal, ∫⁻ n, F n ∂η = ∑' n, ENNReal.ofReal (c n) * F n := by
    intro F
    rw [hη, lintegral_sum_measure]
    congr 1
    funext n
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hwc : Summable fun n => w ^ n * c n :=
    hc.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hw0 n) (hc0 n))
      (fun n => mul_le_of_le_one_left (hc0 n) (pow_le_one₀ hw0 hw1))
  have hmass : η.real univ = ∑' n, c n := by
    rw [measureReal_def, ← setLIntegral_one, Measure.restrict_univ, hlin]
    simp only [mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hc, ENNReal.toReal_ofReal (tsum_nonneg hc0)]
  set j : ℝ := ∑' n, w ^ n * c n with hj
  have hJ : ∫⁻ n, ENNReal.ofReal (w ^ n) ∂η = ENNReal.ofReal j := by
    rw [hlin, hj, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (pow_nonneg hw0 n) (hc0 n)) hwc]
    congr 1
    funext n
    rw [← ENNReal.ofReal_mul (hc0 n), mul_comm]
  have hpow : ∀ k, ∫⁻ n, ENNReal.ofReal (w ^ n) ∂(η.convPow k) = ENNReal.ofReal j ^ k := by
    intro k
    induction k with
    | zero => simp [Measure.convPow_zero]
    | succ k ih =>
      rw [Measure.convPow_succ, Measure.lintegral_conv (measurable_of_countable _), pow_succ, ← ih,
        ← lintegral_mul_const _ (measurable_of_countable _)]
      congr 1
      funext x
      rw [← hJ, ← lintegral_const_mul _ (measurable_of_countable _)]
      congr 1
      funext y
      rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hw0 x)]
  have hj0 : 0 ≤ j := tsum_nonneg fun n => mul_nonneg (pow_nonneg hw0 n) (hc0 n)
  have hexp : HasSum (fun k : ℕ => exp (-η.real univ) * (j ^ k / k.factorial))
      (exp (-η.real univ) * exp j) := by
    refine HasSum.mul_left _ ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp j
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun n => pow_nonneg hw0 n)
    (measurable_of_countable _).aestronglyMeasurable, compoundPoissonLaw, lintegral_sum_measure]
  have hterm : ∀ k : ℕ, ∫⁻ n, ENNReal.ofReal (w ^ n) ∂(ENNReal.ofReal
      (exp (-η.real univ) / k.factorial) • η.convPow k) =
      ENNReal.ofReal (exp (-η.real univ) * (j ^ k / k.factorial)) := by
    intro k
    rw [lintegral_smul_measure, hpow, smul_eq_mul, ← ENNReal.ofReal_pow hj0,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hexp.summable, hexp.tsum_eq,
    ENNReal.toReal_ofReal (by positivity), hmass, ← exp_add]
  congr 1
  ring

/-! ### A Laplace-method limit -/

/- `u ^ (-c) ≤ max 1 u⁻¹` for `u > 0` and `0 ≤ c ≤ 1`. -/
private theorem rpow_neg_le_max {u c : ℝ} (hu : 0 < u) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    u ^ (-c) ≤ max 1 u⁻¹ := by
  rw [Real.rpow_neg hu.le, ← Real.inv_rpow hu.le]
  rcases le_total u⁻¹ 1 with h | h
  · exact (Real.rpow_le_one (inv_nonneg.2 hu.le) h hc0).trans (le_max_left _ _)
  · calc u⁻¹ ^ c ≤ u⁻¹ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hc1
      _ = u⁻¹ := Real.rpow_one _
      _ ≤ max 1 u⁻¹ := le_max_right _ _

/- After `v = σ e^{-λ r}`:
`∫_0^t e^{-l r} Ψ(σ e^{-λ r}) dr = σ^{-l/λ} / λ ∫_{σ e^{-λ t}}^{σ} v^{l/λ - 1} Ψ(v) dv`. -/
private theorem integral_comp_exp_neg {l lam σ t : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (ht : 0 ≤ t) {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Icc (σ * exp (-(lam * t))) σ)) :
    ∫ r in (0 : ℝ)..t, exp (-(l * r)) * Ψ (σ * exp (-(lam * r))) =
      σ ^ (-(l / lam)) / lam * ∫ v in Ioi 0, (Icc (σ * exp (-(lam * t))) σ).indicator
        (fun v => v ^ (l / lam - 1) * Ψ v) v := by
  have hlo : 0 < σ * exp (-(lam * t)) := by positivity
  have hloσ : σ * exp (-(lam * t)) ≤ σ :=
    mul_le_of_le_one_right hσ.le (exp_le_one_iff.2 (by nlinarith))
  have hset : Ioi (0 : ℝ) ∩ Icc (σ * exp (-(lam * t))) σ = Icc (σ * exp (-(lam * t))) σ :=
    inter_eq_right.2 fun v hv => hlo.trans_le hv.1
  rw [setIntegral_indicator measurableSet_Icc, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hloσ]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r => σ * exp (-(lam * r)))
      (σ * (exp (-(lam * r)) * (-lam))) r := by
    intro r _
    have h1 : HasDerivAt (fun r => -(lam * r)) (-lam) r := by
      have h := (hasDerivAt_id r).const_mul (-lam)
      convert h using 1
      · funext s
        simp
      · simp
    exact h1.exp.const_mul σ
  have hcont' : ContinuousOn (fun r => σ * (exp (-(lam * r)) * (-lam))) (uIcc 0 t) := by
    fun_prop
  have himg : (fun r => σ * exp (-(lam * r))) '' uIcc 0 t ⊆ Icc (σ * exp (-(lam * t))) σ := by
    rintro _ ⟨r, hr, rfl⟩
    rw [uIcc_of_le ht] at hr
    exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [hr.2])) hσ.le,
      mul_le_of_le_one_right hσ.le (exp_le_one_iff.2 (by nlinarith [hr.1]))⟩
  have hgc : ContinuousOn (fun v => v ^ (l / lam - 1) * Ψ v) (Icc (σ * exp (-(lam * t))) σ) :=
    (ContinuousOn.rpow_const continuousOn_id
      fun v (hv : v ∈ Icc (σ * exp (-(lam * t))) σ) => Or.inl (hlo.trans_le hv.1).ne').mul hΨ
  have hcv := intervalIntegral.integral_comp_mul_deriv' hderiv hcont' (hgc.mono himg)
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at hcv
  rw [intervalIntegral.integral_symm σ, ← hcv, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [Function.comp]
  have hE : 0 < exp (-(lam * r)) := exp_pos _
  rw [Real.rpow_sub_one (by positivity), Real.mul_rpow hσ.le hE.le, ← Real.exp_mul,
    show -(lam * r) * (l / lam) = -(l * r) by field_simp, Real.rpow_neg hσ.le]
  have : 0 < σ ^ (l / lam) := by positivity
  field_simp

/- The weight of the Laplace method: with `λ = l + (b - y / t)` and `c = l / λ`,
`t⁻¹ e^{l t} σ^{-c} = e^{(y / λ)(log t / t - l)} (σ S(t))^{-c}`. -/
private theorem weight_eq {l b t y σ : ℝ} (hl : 0 < l) (ht : 0 < t) (hσ : 0 < σ)
    (hlam : 0 < l + (b - y / t)) :
    t⁻¹ * exp (l * t) * σ ^ (-(l / (l + (b - y / t)))) =
      exp (y / (l + (b - y / t)) * (log t / t - l)) *
        (σ * (t ^ (1 + b / l) * exp (-((l + b) * t)))) ^ (-(l / (l + (b - y / t)))) := by
  have hS : 0 < t ^ (1 + b / l) * exp (-((l + b) * t)) := by positivity
  rw [Real.mul_rpow hσ.le hS.le, Real.rpow_def_of_pos hS, Real.log_mul
    (Real.rpow_pos_of_pos ht _).ne' (exp_pos _).ne', Real.log_rpow ht, Real.log_exp,
    show t⁻¹ = exp (-log t) by rw [exp_neg, exp_log ht]]
  have key : -log t + l * t = y / (l + (b - y / t)) * (log t / t - l) +
      ((1 + b / l) * log t + -((l + b) * t)) * -(l / (l + (b - y / t))) := by
    have hyt : y = (l + b - (l + (b - y / t))) * t := by field_simp; ring
    generalize l + (b - y / t) = L at hyt hlam ⊢
    subst hyt
    have := hlam.ne'
    have := hl.ne'
    have := ht.ne'
    field_simp
    ring
  rw [show exp (-log t) * exp (l * t) = exp (-log t + l * t) by rw [exp_add], key, exp_add]
  ring

/- **Laplace method for the first generation.** Let `S(t) = t^{1 + b/l} e^{-(l + b) t}`, let
`σ(t) S(t) → κ > 0`, and let `Φ t x r = Ψ t x (σ(t) e^{-(l + x) r})` be kernels with
`0 ≤ Φ t x r ≤ C e^{(l + x) r} / σ(t)`, dominated after the substitution and converging to
`Ψ₀` in the window `x = b - y / t`. Then
`∫_0^b g(x) e^{l t} ∫_0^t e^{-l r} Φ t x r dr dx → (g(b) / l) κ^{-α} ∫_0^∞ v^{α - 1} Ψ₀(v) dv`
with `α = l / (l + b)`. -/
private theorem tendsto_laplace {l b G κ C : ℝ} {g : ℝ → ℝ} (hl : 0 < l) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hκ : 0 < κ) {σ : ℝ → ℝ}
    (hσ : Tendsto (fun t => σ t * (t ^ (1 + b / l) * exp (-((l + b) * t)))) atTop (𝓝 κ))
    {Φ Ψ : ℝ → ℝ → ℝ → ℝ} {Ψ₀ D : ℝ → ℝ}
    (hΦΨ : ∀ᶠ t in atTop, ∀ x ∈ Icc 0 b, ∀ r ∈ Icc 0 t,
      Φ t x r = Ψ t x (σ t * exp (-((l + x) * r))))
    (hΦ0 : ∀ᶠ t in atTop, ∀ x ∈ Icc 0 b, ∀ r ∈ Icc 0 t, 0 ≤ Φ t x r)
    (hΦC : ∀ᶠ t in atTop, ∀ x ∈ Icc 0 b, ∀ r ∈ Icc 0 t,
      Φ t x r ≤ C * exp ((l + x) * r) / σ t)
    (hint : ∀ᶠ t in atTop, IntervalIntegrable (fun x => g x * (exp (l * t) *
      ∫ r in (0 : ℝ)..t, exp (-(l * r)) * Φ t x r)) volume 0 b)
    (hΨm : ∀ t, Measurable fun p : ℝ × ℝ => Ψ t p.1 p.2)
    (hΨc : ∀ᶠ t in atTop, ∀ x ∈ Icc (b / 2) b,
      ContinuousOn (Ψ t x) (Icc (σ t * exp (-((l + x) * t))) (σ t)))
    (hΨD : ∀ᶠ t in atTop, ∀ x ∈ Icc (b / 2) b, ∀ v ∈ Icc (σ t * exp (-((l + x) * t))) (σ t),
      0 ≤ Ψ t x v ∧ v ^ (l / (l + x) - 1) * Ψ t x v ≤ D v)
    (hD0 : ∀ v, 0 < v → 0 ≤ D v) (hD : IntegrableOn D (Ioi 0))
    (hlim : ∀ y, 0 < y → ∀ v, 0 < v → Tendsto (fun t => Ψ t (b - y / t) v) atTop (𝓝 (Ψ₀ v))) :
    Tendsto (fun t => ∫ x in (0 : ℝ)..b, g x * (exp (l * t) *
        ∫ r in (0 : ℝ)..t, exp (-(l * r)) * Φ t x r)) atTop
      (𝓝 (g b / l * κ ^ (-(l / (l + b))) * ∫ v in Ioi 0, v ^ (l / (l + b) - 1) * Ψ₀ v)) := by
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  set q : ℝ := 1 + b / l with hq
  have hq0 : 0 < q := by positivity
  set S : ℝ → ℝ := fun t => t ^ q * exp (-((l + b) * t)) with hS
  have hSpos : ∀ t, 0 < t → 0 < S t := fun t ht => by simp only [hS]; positivity
  have hσ' : Tendsto (fun t => σ t * S t) atTop (𝓝 κ) := hσ
  have hS0 : Tendsto S atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q (l + b) (by positivity)
      refine this.congr fun t => ?_
      simp only [hS, neg_mul]
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact hSpos t ht
  have hσ2 : ∀ᶠ t in atTop, κ / 2 ≤ σ t * S t ∧ σ t * S t ≤ 2 * κ :=
    hσ'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hσpos : ∀ᶠ t in atTop, 0 < σ t := by
    filter_upwards [hσ2, eventually_gt_atTop 0] with t h ht
    by_contra hc
    rw [not_lt] at hc
    nlinarith [hSpos t ht, h.1, mul_nonpos_of_nonpos_of_nonneg hc (hSpos t ht).le]
  have hσtop : Tendsto σ atTop atTop := by
    have h := Tendsto.pos_mul_atTop hκ hσ' (tendsto_inv_nhdsGT_zero.comp hS0)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp]
    field_simp [(hSpos t ht).ne']
  have hlogt : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  set F : ℝ → ℝ → ℝ := fun t x =>
    g x * (exp (l * t) * ∫ r in (0 : ℝ)..t, exp (-(l * r)) * Φ t x r) with hF
  -- the part `x ≤ b / 2` is negligible
  have hsmall : Tendsto (fun t => ∫ x in (0 : ℝ)..b / 2, F t x) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun t => G * |C| * (b / 2) *
        (t ^ (q + 1) * exp (-(b / 2) * t) * (σ t * S t)⁻¹)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q + 1) (b / 2) (by positivity)
      have h2 := (h1.mul (hσ'.inv₀ hκ.ne')).const_mul (G * |C| * (b / 2))
      simpa using h2
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [hσpos, hΦC, hΦ0, eventually_gt_atTop 0] with t hσt hC h0 ht
    have hbound : ∀ x ∈ Set.uIoc 0 (b / 2),
        ‖F t x‖ ≤ G * (exp (l * t) * (|C| * exp (b / 2 * t) / σ t * t)) := by
      intro x hx
      rw [uIoc_of_le (by positivity)] at hx
      have hx' : x ∈ Icc 0 b := ⟨hx.1.le, by linarith [hx.2]⟩
      obtain ⟨g0, gG⟩ := hg x hx'
      have hin : ‖∫ r in (0 : ℝ)..t, exp (-(l * r)) * Φ t x r‖ ≤
          |C| * exp (b / 2 * t) / σ t * |t - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
        rw [uIoc_of_le ht.le] at hr
        have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (h0 x hx' r hr'))]
        have hxr : x * r ≤ b / 2 * t := mul_le_mul hx.2 hr.2 hr.1.le (by positivity)
        have he : exp (-(l * r)) * exp ((l + x) * r) = exp (x * r) := by
          rw [← exp_add]
          ring_nf
        calc exp (-(l * r)) * Φ t x r ≤ exp (-(l * r)) * (C * exp ((l + x) * r) / σ t) :=
              mul_le_mul_of_nonneg_left (hC x hx' r hr') (exp_pos _).le
          _ = C * exp (x * r) / σ t := by rw [← he]; ring
          _ ≤ |C| * exp (b / 2 * t) / σ t := by
              refine div_le_div_of_nonneg_right ?_ hσt.le
              exact mul_le_mul (le_abs_self C) (exp_le_exp.2 hxr) (exp_pos _).le (abs_nonneg C)
      rw [sub_zero, abs_of_pos ht] at hin
      simp only [hF]
      rw [norm_mul, Real.norm_of_nonneg g0, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul gG (mul_le_mul_of_nonneg_left hin (exp_pos _).le) (by positivity) hG
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans (le_of_eq ?_)
    have e1 : exp (l * t) * exp (b / 2 * t) * exp (-((l + b) * t)) = exp (-(b / 2) * t) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < b / 2), ← e1, Real.rpow_add_one ht.ne']
    simp only [hS]
    have := (Real.rpow_pos_of_pos ht q).ne'
    have := hσt.ne'
    field_simp
  -- the part `x ≥ b / 2`, after `x = b - y / t` and `v = σ e^{-(l + x) r}`
  set Inner : ℝ → ℝ → ℝ := fun t y => ∫ v in Ioi 0,
      (Icc (σ t * exp (-((l + (b - y / t)) * t))) (σ t)).indicator
        (fun v => v ^ (l / (l + (b - y / t)) - 1) * Ψ t ((b - y / t)) v) v with hInner
  set H : ℝ → ℝ → ℝ := fun t y => (Iic (b * t / 2)).indicator (fun y =>
      g ((b - y / t)) * (exp (y / (l + (b - y / t)) * (log t / t - l)) *
        ((σ t * S t) ^ (-(l / (l + (b - y / t)))) * (1 / (l + (b - y / t)) * Inner t y)))) y with hH
  have hxsb : ∀ t, 0 < t → ∀ y ∈ Icc 0 (b * t / 2), (b - y / t) ∈ Icc (b / 2) b := by
    intro t ht y hy
    have h1 : y / t ≤ b / 2 := by rw [div_le_iff₀ ht]; linarith [hy.2]
    have h2 : 0 ≤ y / t := div_nonneg hy.1 ht.le
    constructor <;> linarith
  have hBeq : ∀ᶠ t in atTop, ∫ x in b / 2..b, F t x = ∫ y in Ioi 0, H t y := by
    filter_upwards [hσpos, hΦΨ, hΨc, eventually_gt_atTop 0] with t hσt hΦΨt hΨct ht
    have h := intervalIntegral.integral_comp_sub_div (f := F t) (a := 0) (b := b * t / 2)
      ht.ne' b
    have e1 : b - b * t / 2 / t = b / 2 := by field_simp; ring
    have e2 : b - 0 / t = b := by simp
    rw [e1, e2, smul_eq_mul] at h
    simp only [hH]
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le (by positivity)]
    have h2 : ∫ y in (0 : ℝ)..b * t / 2, g ((b - y / t)) *
        (exp (y / (l + (b - y / t)) * (log t / t - l)) *
        ((σ t * S t) ^ (-(l / (l + (b - y / t)))) * (1 / (l + (b - y / t)) * Inner t y))) =
        t⁻¹ * ∫ y in (0 : ℝ)..b * t / 2, F t (b - y / t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by positivity)] at hy
      have hx := hxsb t ht y hy
      have hx' : (b - y / t) ∈ Icc 0 b := ⟨by linarith [hx.1], hx.2⟩
      have hlam : 0 < l + (b - y / t) := by linarith [hx.1]
      have hsub : ∫ r in (0 : ℝ)..t, exp (-(l * r)) * Φ t ((b - y / t)) r =
          σ t ^ (-(l / (l + (b - y / t)))) / (l + (b - y / t)) * Inner t y := by
        rw [← integral_comp_exp_neg hlam hσt ht.le (hΨct _ hx)]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le ht.le] at hr
        rw [hΦΨt _ hx' r hr]
      simp only [hF] at hsub ⊢
      rw [hsub]
      have hw := weight_eq (y := y) (b := b) hl ht hσt hlam
      rw [← hq] at hw
      simp only [hS]
      rw [show t⁻¹ * (g (b - y / t) * (exp (l * t) * (σ t ^ (-(l / (l + (b - y / t)))) /
          (l + (b - y / t)) * Inner t y))) = g (b - y / t) * ((t⁻¹ * exp (l * t) *
          σ t ^ (-(l / (l + (b - y / t))))) * (1 / (l + (b - y / t)) * Inner t y)) by ring, hw]
      ring
    rw [h2, h]
    field_simp
  have hlogbd : ∀ᶠ t in atTop, log t / t - l ≤ -(l / 2) := by
    filter_upwards [hlogt.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < l / 2))] with t ht
    linarith
  set M : ℝ := max 1 (2 / κ) with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  set ID : ℝ := ∫ v in Ioi 0, D v with hID
  have hID0 : 0 ≤ ID := setIntegral_nonneg measurableSet_Ioi fun v hv => hD0 v hv
  set k : ℝ := l / (2 * (l + b)) with hk
  have hk0 : 0 < k := by positivity
  have hInm : ∀ t, Measurable (Inner t) := by
    intro t
    have hset : MeasurableSet {p : ℝ × ℝ |
        σ t * exp (-((l + (b - p.1 / t)) * t)) ≤ p.2 ∧ p.2 ≤ σ t} :=
      (measurableSet_le (by fun_prop) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hΨ' : Measurable fun p : ℝ × ℝ => Ψ t (b - p.1 / t) p.2 :=
      (hΨm t).comp (f := fun p : ℝ × ℝ => (b - p.1 / t, p.2)) (by fun_prop)
    have hQ : Measurable fun p : ℝ × ℝ =>
        (Icc (σ t * exp (-((l + (b - p.1 / t)) * t))) (σ t)).indicator
          (fun v => v ^ (l / (l + (b - p.1 / t)) - 1) * Ψ t (b - p.1 / t) v) p.2 := by
      have hfun : (fun p : ℝ × ℝ =>
          (Icc (σ t * exp (-((l + (b - p.1 / t)) * t))) (σ t)).indicator
            (fun v => v ^ (l / (l + (b - p.1 / t)) - 1) * Ψ t (b - p.1 / t) v) p.2) =
          fun p => if σ t * exp (-((l + (b - p.1 / t)) * t)) ≤ p.2 ∧ p.2 ≤ σ t then
            p.2 ^ (l / (l + (b - p.1 / t)) - 1) * Ψ t (b - p.1 / t) p.2 else 0 := by
        funext p
        simp only [Set.indicator_apply, Set.mem_Icc]
      rw [hfun]
      exact Measurable.ite hset ((by fun_prop : Measurable fun p : ℝ × ℝ =>
        p.2 ^ (l / (l + (b - p.1 / t)) - 1)).mul hΨ') measurable_const
    simp only [hInner]
    exact (hQ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
  have hHm : ∀ t, AEStronglyMeasurable (H t) (volume.restrict (Ioi 0)) := by
    intro t
    have hIt := hInm t
    have hm : Measurable fun y => g (b - y / t) * (exp (y / (l + (b - y / t)) * (log t / t - l)) *
        ((σ t * S t) ^ (-(l / (l + (b - y / t)))) * (1 / (l + (b - y / t)) * Inner t y))) := by
      fun_prop
    exact (hm.indicator measurableSet_Iic).aestronglyMeasurable
  have hHb : ∀ᶠ t in atTop, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ‖H t y‖ ≤ G * (exp (-k * y) * (M * (1 / l * ID))) := by
    filter_upwards [hσpos, hσ2, hlogbd, hΨD, eventually_gt_atTop 0] with t hσt hσ2t hlt hΨDt ht
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hy
    have hbd0 : 0 ≤ G * (exp (-k * y) * (M * (1 / l * ID))) := by positivity
    by_cases hyc : y ∈ Iic (b * t / 2)
    · simp only [hH]
      rw [indicator_of_mem hyc]
      have hx := hxsb t ht y ⟨hy0.le, hyc⟩
      have hx' : b - y / t ∈ Icc 0 b := ⟨by linarith [hx.1], hx.2⟩
      obtain ⟨g0, gG⟩ := hg _ hx'
      have hlam : 0 < l + (b - y / t) := by linarith [hx.1]
      have hlamle : l + (b - y / t) ≤ l + b := by linarith [hx.2]
      have hc0 : 0 ≤ l / (l + (b - y / t)) := by positivity
      have hc1 : l / (l + (b - y / t)) ≤ 1 := (div_le_one hlam).2 (by linarith [hx.1])
      have hIn0 : 0 ≤ Inner t y := by
        simp only [hInner]
        refine setIntegral_nonneg measurableSet_Ioi fun v hv => ?_
        by_cases hvc : v ∈ Icc (σ t * exp (-((l + (b - y / t)) * t))) (σ t)
        · rw [indicator_of_mem hvc]
          exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.1 hv).le _) (hΨDt _ hx v hvc).1
        · rw [indicator_of_notMem hvc]
      have hInle : Inner t y ≤ ID := by
        simp only [hInner, hID]
        refine integral_mono_of_nonneg ?_ hD ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
          by_cases hvc : v ∈ Icc (σ t * exp (-((l + (b - y / t)) * t))) (σ t)
          · rw [Pi.zero_apply, indicator_of_mem hvc]
            exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.1 hv).le _) (hΨDt _ hx v hvc).1
          · rw [Pi.zero_apply, indicator_of_notMem hvc]
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
          by_cases hvc : v ∈ Icc (σ t * exp (-((l + (b - y / t)) * t))) (σ t)
          · rw [indicator_of_mem hvc]
            exact (hΨDt _ hx v hvc).2
          · rw [indicator_of_notMem hvc]
            exact hD0 v hv
      have hW : exp (y / (l + (b - y / t)) * (log t / t - l)) ≤ exp (-k * y) := by
        refine exp_le_exp.2 ?_
        have h1 : y / (l + (b - y / t)) * (log t / t - l) ≤ y / (l + (b - y / t)) * (-(l / 2)) :=
          mul_le_mul_of_nonneg_left hlt (div_nonneg hy0.le hlam.le)
        have h2 : y / (l + b) ≤ y / (l + (b - y / t)) :=
          div_le_div_of_nonneg_left hy0.le hlam hlamle
        have h3 : -k * y = -(l / 2) * (y / (l + b)) := by
          simp only [hk]
          field_simp
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ l / 2)]
      have hR : (σ t * S t) ^ (-(l / (l + (b - y / t)))) ≤ M := by
        refine (rpow_neg_le_max (by positivity) hc0 hc1).trans (max_le_max le_rfl ?_)
        calc (σ t * S t)⁻¹ ≤ (κ / 2)⁻¹ := inv_anti₀ (by positivity) hσ2t.1
          _ = 2 / κ := by rw [inv_div]
      have hL : 1 / (l + (b - y / t)) ≤ 1 / l := one_div_le_one_div_of_le hl (by linarith [hx.1])
      have hval0 : 0 ≤ g (b - y / t) * (exp (y / (l + (b - y / t)) * (log t / t - l)) *
          ((σ t * S t) ^ (-(l / (l + (b - y / t)))) * (1 / (l + (b - y / t)) * Inner t y))) := by
        have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ σ t * S t) (-(l / (l + (b - y / t))))
        positivity
      rw [Real.norm_of_nonneg hval0]
      refine mul_le_mul gG (mul_le_mul hW (mul_le_mul hR (mul_le_mul hL hInle hIn0
        (by positivity)) (by positivity) hM0) (by positivity) (exp_pos _).le) (by positivity) hG
    · simp only [hH]
      rw [indicator_of_notMem hyc, norm_zero]
      exact hbd0
  set K : ℝ := ∫ v in Ioi 0, v ^ (l / (l + b) - 1) * Ψ₀ v with hK
  have hHlim : ∀ᵐ y ∂(volume.restrict (Ioi 0)), Tendsto (fun t => H t y) atTop
      (𝓝 (g b * (exp (y / (l + b) * (0 - l)) *
        (κ ^ (-(l / (l + b))) * (1 / (l + b) * K))))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hy
    have hd : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
    have hx : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝[≤] b) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hd, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact Set.mem_Iic.2 (by have := div_nonneg hy0.le ht.le; linarith)
    have hlam : Tendsto (fun t : ℝ => l + (b - y / t)) atTop (𝓝 (l + b)) :=
      tendsto_const_nhds.add hd
    have hlb : l + b ≠ 0 := by positivity
    have hc : Tendsto (fun t : ℝ => l / (l + (b - y / t))) atTop (𝓝 (l / (l + b))) :=
      tendsto_const_nhds.div hlam hlb
    have hlo : Tendsto (fun t => σ t * exp (-((l + (b - y / t)) * t))) atTop (𝓝 0) := by
      have h := (hσ'.mul_const (exp y)).div_atTop (tendsto_rpow_atTop hq0)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [hS]
      have he : exp (-((l + (b - y / t)) * t)) = exp (-((l + b) * t)) * exp y := by
        rw [← exp_add]
        congr 1
        field_simp
        ring
      rw [he]
      have := (Real.rpow_pos_of_pos ht q).ne'
      field_simp
    have hIn : Tendsto (fun t => Inner t y) atTop (𝓝 K) := by
      simp only [hInner, hK]
      refine tendsto_integral_filter_of_dominated_convergence D ?_ ?_ hD ?_
      · refine Eventually.of_forall fun t => ?_
        have hΨ' : Measurable fun v => Ψ t (b - y / t) v :=
          (hΨm t).comp (f := fun v => (b - y / t, v)) (by fun_prop)
        exact (Measurable.indicator (by fun_prop) measurableSet_Icc).aestronglyMeasurable
      · filter_upwards [hΨD, eventually_ge_atTop (2 * y / b), eventually_gt_atTop 0]
          with t hΨDt hty ht
        have hyt : y ≤ b * t / 2 := by
          rw [div_le_iff₀ hb] at hty
          linarith
        have hx' := hxsb t ht y ⟨hy0.le, hyt⟩
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
        by_cases hvc : v ∈ Icc (σ t * exp (-((l + (b - y / t)) * t))) (σ t)
        · rw [indicator_of_mem hvc]
          have h := hΨDt _ hx' v hvc
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.1 hv).le _) h.1)]
          exact h.2
        · rw [indicator_of_notMem hvc, norm_zero]
          exact hD0 v hv
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
        have hv0 : 0 < v := hv
        have hev : ∀ᶠ t in atTop, v ^ (l / (l + (b - y / t)) - 1) * Ψ t (b - y / t) v =
            (Icc (σ t * exp (-((l + (b - y / t)) * t))) (σ t)).indicator
              (fun v => v ^ (l / (l + (b - y / t)) - 1) * Ψ t (b - y / t) v) v := by
          filter_upwards [hlo.eventually (gt_mem_nhds hv0), hσtop.eventually_ge_atTop v]
            with t h1 h2
          rw [indicator_of_mem (show v ∈ Icc (σ t * exp (-((l + (b - y / t)) * t))) (σ t) from
            ⟨h1.le, h2⟩)]
        refine Tendsto.congr' hev ?_
        exact (tendsto_const_nhds.rpow (hc.sub_const 1) (Or.inl hv0.ne')).mul (hlim y hy0 v hv0)
    have hev : ∀ᶠ t in atTop, g (b - y / t) * (exp (y / (l + (b - y / t)) * (log t / t - l)) *
        ((σ t * S t) ^ (-(l / (l + (b - y / t)))) * (1 / (l + (b - y / t)) * Inner t y))) =
        H t y := by
      have hlin := (tendsto_id.const_mul_atTop hb).atTop_div_const (two_pos (α := ℝ))
      filter_upwards [hlin.eventually_ge_atTop y] with t ht
      simp only [hH]
      rw [indicator_of_mem (Set.mem_Iic.2 (by simpa using ht))]
    refine Tendsto.congr' hev ?_
    refine (hgc.tendsto.comp hx).mul (Tendsto.mul ?_ (Tendsto.mul ?_ (Tendsto.mul ?_ hIn)))
    · exact (Real.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds.div hlam hlb).mul (hlogt.sub tendsto_const_nhds))
    · exact hσ'.rpow hc.neg (Or.inl hκ.ne')
    · exact tendsto_const_nhds.div hlam hlb
  have hlarge : Tendsto (fun t => ∫ x in b / 2..b, F t x) atTop
      (𝓝 (∫ y in Ioi 0, g b * (exp (y / (l + b) * (0 - l)) *
        (κ ^ (-(l / (l + b))) * (1 / (l + b) * K))))) := by
    refine (tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hHm) hHb
      ?_ hHlim).congr' ?_
    · exact ((exp_neg_integrableOn_Ioi 0 hk0).mul_const _).const_mul G
    · filter_upwards [hBeq] with t ht
      exact ht.symm
  have hval : ∫ y in Ioi 0, g b * (exp (y / (l + b) * (0 - l)) *
      (κ ^ (-(l / (l + b))) * (1 / (l + b) * K))) = g b / l * κ ^ (-(l / (l + b))) * K := by
    have hfun : (fun y => g b * (exp (y / (l + b) * (0 - l)) *
        (κ ^ (-(l / (l + b))) * (1 / (l + b) * K)))) =
        fun y => (g b * (κ ^ (-(l / (l + b))) * (1 / (l + b) * K))) *
          exp (-(l / (l + b)) * y) := by
      funext y
      rw [show y / (l + b) * (0 - l) = -(l / (l + b)) * y by ring]
      ring
    have hα : 0 < l / (l + b) := by positivity
    rw [hfun, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    have : l + b ≠ 0 := by positivity
    simp only [mul_zero, exp_zero]
    field_simp
  rw [← hval]
  have hsum := hsmall.add hlarge
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hint] with t hint_t
  have hsub1 : uIcc 0 (b / 2) ⊆ uIcc 0 b :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith))
  have hsub2 : uIcc (b / 2) b ⊆ uIcc 0 b :=
    Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith)) Set.right_mem_uIcc
  exact intervalIntegral.integral_add_adjacent_intervals (hint_t.mono_set hsub1)
    (hint_t.mono_set hsub2)

/-! ### The tail of the first generation -/

/- `(1 - u)^N → e^{-c}` when `u → 0`, `u ≥ 0` and `N u → c`. -/
private theorem tendsto_one_sub_pow {u : ℝ → ℝ} {N : ℝ → ℕ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hu0 : ∀ᶠ t in atTop, 0 ≤ u t)
    (hNu : Tendsto (fun t => (N t : ℝ) * u t) atTop (𝓝 c)) :
    Tendsto (fun t => (1 - u t) ^ N t) atTop (𝓝 (exp (-c))) := by
  have hu1 : ∀ᶠ t in atTop, u t < 1 := hu.eventually (gt_mem_nhds one_pos)
  have hlow : Tendsto (fun t => -((N t : ℝ) * u t) / (1 - u t)) atTop (𝓝 (-c)) := by
    have h := hNu.neg.div (tendsto_const_nhds.sub hu) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at h
    exact h
  have hlog : Tendsto (fun t => (N t : ℝ) * log (1 - u t)) atTop (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hNu.neg ?_ ?_
    · filter_upwards [hu0, hu1] with t h0 h1
      have hpos : 0 < 1 - u t := by linarith
      have h := Real.one_sub_inv_le_log_of_pos hpos
      have e : 1 - (1 - u t)⁻¹ = -u t / (1 - u t) := by field_simp; ring
      rw [e] at h
      calc -((N t : ℝ) * u t) / (1 - u t) = (N t : ℝ) * (-u t / (1 - u t)) := by ring
        _ ≤ (N t : ℝ) * log (1 - u t) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    · filter_upwards [hu1] with t h1
      have hpos : 0 < 1 - u t := by linarith
      have h := Real.log_le_sub_one_of_pos hpos
      calc (N t : ℝ) * log (1 - u t) ≤ (N t : ℝ) * (1 - u t - 1) :=
            mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = -((N t : ℝ) * u t) := by ring
  refine ((Real.continuous_exp.tendsto _).comp hlog).congr' ?_
  filter_upwards [hu1] with t h1
  simp only [Function.comp]
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

/- `v ^ s e^{-c v}` is integrable on `(0, ∞)` for `s > -1` and `c > 0`. -/
private theorem integrableOn_rpow_mul_exp_neg {s c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    IntegrableOn (fun v : ℝ => v ^ s * exp (-c * v)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hc).congr_fun
    (fun v _ => by simp only [Real.rpow_one]) measurableSet_Ioi

/- The masses of `firstClusterIntensity` are nonnegative. -/
private theorem cluster_nonneg {V₀ a₀ d₀ u₁ b G t : ℝ} {g : ℝ → ℝ} (hV₀ : 0 < V₀)
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (ht : 0 ≤ t)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (n : ℕ) :
    0 ≤ u₁ * V₀ * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
      exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n := by
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun s hs => ?_)
  refine intervalIntegral.integral_nonneg hb.le fun x hx => ?_
  have := (hg x hx).1
  have := prob_nonneg (by linarith [hx.1] : 0 ≤ a₀ + x) hd₀ (by linarith [hs.2] : 0 ≤ t - s) n
  positivity

/- Kendall's tail `P(X r > N)` for birth rate `a₀ + x` and death rate `d₀`, in closed form. -/
private noncomputable def tailKernel (a₀ d₀ : ℝ) (N : ℕ) (x r : ℝ) : ℝ :=
  (a₀ - d₀ + x) * exp ((a₀ - d₀ + x) * r) / ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀) *
    (1 - (a₀ - d₀ + x) / ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀)) ^ N

/- The tail kernel after the substitution `v = (N + 1) e^{-(λ₀ + x) r}`. -/
private noncomputable def tailKernelV (a₀ d₀ : ℝ) (N : ℕ) (x v : ℝ) : ℝ :=
  (a₀ - d₀ + x) * ((N : ℝ) + 1) / ((a₀ + x) * ((N : ℝ) + 1) - d₀ * v) *
    (1 - (a₀ - d₀ + x) * v / ((a₀ + x) * ((N : ℝ) + 1) - d₀ * v)) ^ N

private theorem hasSum_tailKernel {a₀ d₀ x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (N : ℕ) :
    HasSum (fun n => (if N < n then (1 : ℝ) else 0) * prob (a₀ + x) d₀ r n)
      (tailKernel a₀ d₀ N x r) := by
  have hda' : d₀ < a₀ + x := by linarith
  have ha : 0 ≤ a₀ + x := by linarith
  have h := hasSum_tail hd₀ hda' hr N
  have e : a₀ + x - d₀ = a₀ - d₀ + x := by ring
  have h1 := one_sub_extinctionProb_of_ne ha hr hda'.ne'
  have h2 := one_sub_geomRatio_of_ne ha hr hda'.ne'
  rw [e] at h1 h2
  have h3 : geomRatio (a₀ + x) d₀ r =
      1 - (a₀ - d₀ + x) / ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀) := by linarith
  rw [h1, h3] at h
  exact h

private theorem tailKernel_nonneg {a₀ d₀ x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (N : ℕ) : 0 ≤ tailKernel a₀ d₀ N x r :=
  (hasSum_tailKernel hd₀ hda hx hr N).nonneg fun n => mul_nonneg (by split_ifs <;> norm_num)
    (prob_nonneg (by linarith) hd₀ hr n)

/- Markov's bound `P(X r > N) ≤ E[X r] / (N + 1)`. -/
private theorem tailKernel_le {a₀ d₀ x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (N : ℕ) :
    tailKernel a₀ d₀ N x r ≤ 1 * exp ((a₀ - d₀ + x) * r) / ((N : ℝ) + 1) := by
  have ha : 0 ≤ a₀ + x := by linarith
  have hσ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hm := (hasSum_mul_prob ha hd₀ hr).div_const ((N : ℝ) + 1)
  have e : a₀ + x - d₀ = a₀ - d₀ + x := by ring
  rw [e] at hm
  rw [one_mul]
  refine hasSum_le (fun n => ?_) (hasSum_tailKernel hd₀ hda hx hr N) hm
  have hp := prob_nonneg ha hd₀ hr n
  split_ifs with hn
  · rw [one_mul, le_div_iff₀ hσ]
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    nlinarith
  · rw [zero_mul]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hσ.le

private theorem tailKernel_eq {a₀ d₀ x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (N : ℕ) :
    tailKernel a₀ d₀ N x r =
      tailKernelV a₀ d₀ N x (((N : ℝ) + 1) * exp (-((a₀ - d₀ + x) * r))) := by
  have hE : 1 ≤ exp ((a₀ - d₀ + x) * r) := one_le_exp (mul_nonneg (by linarith) hr)
  have hD' : 0 < (a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀ := by nlinarith
  have hσt : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp only [tailKernel, tailKernelV]
  rw [exp_neg]
  have hden : (a₀ + x) * ((N : ℝ) + 1) - d₀ * (((N : ℝ) + 1) * (exp ((a₀ - d₀ + x) * r))⁻¹) =
      ((N : ℝ) + 1) * ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀) / exp ((a₀ - d₀ + x) * r) := by
    field_simp
  rw [hden]
  have h1 : (a₀ - d₀ + x) * ((N : ℝ) + 1) / (((N : ℝ) + 1) *
      ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀) / exp ((a₀ - d₀ + x) * r)) =
        (a₀ - d₀ + x) * exp ((a₀ - d₀ + x) * r) /
          ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀) := by
    field_simp
  have h2 : (a₀ - d₀ + x) * (((N : ℝ) + 1) * (exp ((a₀ - d₀ + x) * r))⁻¹) /
      (((N : ℝ) + 1) * ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀) /
        exp ((a₀ - d₀ + x) * r)) =
          (a₀ - d₀ + x) / ((a₀ + x) * exp ((a₀ - d₀ + x) * r) - d₀) := by
    field_simp
  rw [h1, h2]

private theorem tailKernelV_den {a₀ d₀ x v : ℝ} (hd₀ : 0 ≤ d₀) (N : ℕ) (hv : v ≤ (N : ℝ) + 1) :
    (a₀ - d₀ + x) * ((N : ℝ) + 1) ≤ (a₀ + x) * ((N : ℝ) + 1) - d₀ * v := by
  nlinarith

private theorem continuousOn_tailKernelV {a₀ d₀ x lo : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀)
    (hx : 0 ≤ x) (N : ℕ) :
    ContinuousOn (tailKernelV a₀ d₀ N x) (Icc lo ((N : ℝ) + 1)) := by
  have hne : ∀ v ∈ Icc lo ((N : ℝ) + 1), (a₀ + x) * ((N : ℝ) + 1) - d₀ * v ≠ 0 := fun v hv => by
    have := tailKernelV_den (a₀ := a₀) (x := x) hd₀ N hv.2
    have : 0 < (a₀ - d₀ + x) * ((N : ℝ) + 1) := mul_pos (by linarith) (by positivity)
    linarith
  unfold tailKernelV
  exact (continuousOn_const.div (by fun_prop) hne).mul
    ((continuousOn_const.sub ((by fun_prop : ContinuousOn (fun v => (a₀ - d₀ + x) * v) _).div
      (by fun_prop) hne)).pow _)

/- Domination of the substituted tail kernel on `x ∈ [b / 2, b]`. -/
private theorem tailKernelV_bound {a₀ d₀ b x v : ℝ} {N : ℕ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀)
    (hb : 0 < b) (hx : x ∈ Icc (b / 2) b) (hv0 : 0 < v) (hv : v ≤ (N : ℝ) + 1) (hN : 1 ≤ N) :
    0 ≤ tailKernelV a₀ d₀ N x v ∧
      v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) * tailKernelV a₀ d₀ N x v ≤
        (v ^ ((a₀ - d₀) / (a₀ - d₀ + b) - 1) + v ^ ((a₀ - d₀) / (a₀ - d₀ + b / 2) - 1)) *
          exp (-((a₀ - d₀) / (2 * (a₀ + b))) * v) := by
  have hl : 0 < a₀ - d₀ := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hlx : 0 < a₀ - d₀ + x := by linarith
  have hσt : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hdn := tailKernelV_den (a₀ := a₀) (x := x) hd₀ N hv
  have hdpos : 0 < (a₀ + x) * ((N : ℝ) + 1) - d₀ * v := lt_of_lt_of_le (mul_pos hlx hσt) hdn
  set A := (a₀ - d₀ + x) * ((N : ℝ) + 1) / ((a₀ + x) * ((N : ℝ) + 1) - d₀ * v) with hA
  set B := (a₀ - d₀ + x) * v / ((a₀ + x) * ((N : ℝ) + 1) - d₀ * v) with hB
  set c₁ := (a₀ - d₀) / (2 * (a₀ + b)) with hc₁
  have hA0 : 0 ≤ A := by positivity
  have hA1 : A ≤ 1 := (div_le_one hdpos).2 hdn
  have hB0 : 0 ≤ B := by positivity
  have hB1 : B ≤ 1 := (div_le_one hdpos).2 (by nlinarith)
  have hΨeq : tailKernelV a₀ d₀ N x v = A * (1 - B) ^ N := rfl
  have hNB : c₁ * v ≤ N * B := by
    rw [hB, mul_div_assoc', le_div_iff₀ hdpos]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (a₀ + x) * ((N : ℝ) + 1) - d₀ * v ≤ (a₀ + b) * ((N : ℝ) + 1) := by
      nlinarith [hx.2]
    have h2 : c₁ * v * ((a₀ + b) * ((N : ℝ) + 1)) = (a₀ - d₀) / 2 * v * ((N : ℝ) + 1) := by
      have : a₀ + b ≠ 0 := by linarith
      simp only [hc₁]
      field_simp
    have h3 : (a₀ - d₀) / 2 * v * ((N : ℝ) + 1) ≤ (a₀ - d₀) * v * N := by
      nlinarith [mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ (a₀ - d₀) / 2 * v)]
    have h4 : (a₀ - d₀) * v * N ≤ N * ((a₀ - d₀ + x) * v) := by
      have : 0 ≤ (N : ℝ) * x * v := by positivity
      nlinarith
    have hc0 : 0 ≤ c₁ * v :=
      mul_nonneg (by simp only [hc₁]; exact div_nonneg hl.le (by linarith)) hv0.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hc0]
  have hpow : (1 - B) ^ N ≤ exp (-c₁ * v) := by
    calc (1 - B) ^ N ≤ exp (-B) ^ N := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg B) _
      _ = exp (N * -B) := (Real.exp_nat_mul _ _).symm
      _ ≤ exp (-c₁ * v) := exp_le_exp.2 (by nlinarith)
  have hP0 : 0 ≤ (1 - B) ^ N := pow_nonneg (by linarith) _
  have hΨle : A * (1 - B) ^ N ≤ exp (-c₁ * v) := by
    calc A * (1 - B) ^ N ≤ 1 * exp (-c₁ * v) := mul_le_mul hA1 hpow hP0 zero_le_one
      _ = exp (-c₁ * v) := one_mul _
  have hΨ0 : 0 ≤ A * (1 - B) ^ N := mul_nonneg hA0 hP0
  rw [hΨeq]
  refine ⟨hΨ0, ?_⟩
  have he1 : (a₀ - d₀) / (a₀ - d₀ + b) ≤ (a₀ - d₀) / (a₀ - d₀ + x) :=
    div_le_div_of_nonneg_left hl.le hlx (by linarith [hx.2])
  have he2 : (a₀ - d₀) / (a₀ - d₀ + x) ≤ (a₀ - d₀) / (a₀ - d₀ + b / 2) :=
    div_le_div_of_nonneg_left hl.le (by linarith) (by linarith [hx.1])
  have hrp : v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) ≤
      v ^ ((a₀ - d₀) / (a₀ - d₀ + b) - 1) + v ^ ((a₀ - d₀) / (a₀ - d₀ + b / 2) - 1) := by
    rcases le_total v 1 with h | h
    · have := Real.rpow_le_rpow_of_exponent_ge hv0 h (by linarith :
        (a₀ - d₀) / (a₀ - d₀ + b) - 1 ≤ (a₀ - d₀) / (a₀ - d₀ + x) - 1)
      have := Real.rpow_nonneg hv0.le ((a₀ - d₀) / (a₀ - d₀ + b / 2) - 1)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h (by linarith :
        (a₀ - d₀) / (a₀ - d₀ + x) - 1 ≤ (a₀ - d₀) / (a₀ - d₀ + b / 2) - 1)
      have := Real.rpow_nonneg hv0.le ((a₀ - d₀) / (a₀ - d₀ + b) - 1)
      linarith
  exact mul_le_mul hrp hΨle hΨ0 (by positivity)

/- In the window `x = b - y / t`, the substituted tail kernel tends to
`r₀ e^{-r₀ v}` with `r₀ = (λ₀ + b) / (a₀ + b)`. -/
private theorem tendsto_tailKernelV {a₀ d₀ b y v : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀)
    (hb : 0 < b) (hy : 0 < y) (hv : 0 < v) {N : ℝ → ℕ}
    (hN : Tendsto (fun t => (N t : ℝ) + 1) atTop atTop) :
    Tendsto (fun t => tailKernelV a₀ d₀ (N t) (b - y / t) v) atTop
      (𝓝 ((a₀ - d₀ + b) / (a₀ + b) * exp (-((a₀ - d₀ + b) / (a₀ + b) * v)))) := by
  have hd : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
  have hinv := hN.inv_tendsto_atTop
  have hab : a₀ + b ≠ 0 := by have : 0 < a₀ := by linarith
                              positivity
  have hab' : (0 : ℝ) < a₀ + b := by have : 0 < a₀ := by linarith
                                     positivity
  have hden' : Tendsto (fun t => (a₀ + (b - y / t)) - d₀ * v * ((N t : ℝ) + 1)⁻¹) atTop
      (𝓝 (a₀ + b)) := by
    simpa using (tendsto_const_nhds.add hd).sub (hinv.const_mul (d₀ * v))
  have hA : Tendsto (fun t => (a₀ - d₀ + (b - y / t)) / ((a₀ + (b - y / t)) -
      d₀ * v * ((N t : ℝ) + 1)⁻¹)) atTop (𝓝 ((a₀ - d₀ + b) / (a₀ + b))) :=
    (tendsto_const_nhds.add hd).div hden' hab
  have hB : Tendsto (fun t => (a₀ - d₀ + (b - y / t)) * v * ((N t : ℝ) + 1)⁻¹ /
      ((a₀ + (b - y / t)) - d₀ * v * ((N t : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have h : Tendsto (fun t => (a₀ - d₀ + (b - y / t)) * v * ((N t : ℝ) + 1)⁻¹ /
        ((a₀ + (b - y / t)) - d₀ * v * ((N t : ℝ) + 1)⁻¹)) atTop
          (𝓝 ((a₀ - d₀ + b) * v * 0 / (a₀ + b))) :=
      ((((tendsto_const_nhds (x := a₀ - d₀)).add hd).mul_const v).mul hinv).div hden' hab
    rw [mul_zero, zero_div] at h
    exact h
  have hev := hden'.eventually (lt_mem_nhds hab')
  have hpos : ∀ᶠ t in atTop, 0 < (a₀ + (b - y / t)) * ((N t : ℝ) + 1) - d₀ * v := by
    filter_upwards [hev] with t ht
    have hσt : (0 : ℝ) < (N t : ℝ) + 1 := by positivity
    have : (a₀ + (b - y / t)) * ((N t : ℝ) + 1) - d₀ * v =
        ((a₀ + (b - y / t)) - d₀ * v * ((N t : ℝ) + 1)⁻¹) * ((N t : ℝ) + 1) := by field_simp
    rw [this]
    positivity
  have hNB : Tendsto (fun t => (N t : ℝ) * ((a₀ - d₀ + (b - y / t)) * v /
      ((a₀ + (b - y / t)) * ((N t : ℝ) + 1) - d₀ * v))) atTop
        (𝓝 ((a₀ - d₀ + b) / (a₀ + b) * v)) := by
    have h : Tendsto (fun t => (1 - ((N t : ℝ) + 1)⁻¹) * ((a₀ - d₀ + (b - y / t)) /
        ((a₀ + (b - y / t)) - d₀ * v * ((N t : ℝ) + 1)⁻¹) * v)) atTop
          (𝓝 ((1 - 0) * ((a₀ - d₀ + b) / (a₀ + b) * v))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (hA.mul_const v)
    rw [sub_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos, hev] with t hp _
    have hσt : (0 : ℝ) < (N t : ℝ) + 1 := by positivity
    field_simp
    ring
  have hu : Tendsto (fun t => (a₀ - d₀ + (b - y / t)) * v /
      ((a₀ + (b - y / t)) * ((N t : ℝ) + 1) - d₀ * v)) atTop (𝓝 0) := by
    refine hB.congr' ?_
    filter_upwards [hpos, hev] with t hp _
    have hσt : (0 : ℝ) < (N t : ℝ) + 1 := by positivity
    field_simp
  have hu0 : ∀ᶠ t in atTop, 0 ≤ (a₀ - d₀ + (b - y / t)) * v /
      ((a₀ + (b - y / t)) * ((N t : ℝ) + 1) - d₀ * v) := by
    filter_upwards [hpos, eventually_gt_atTop (2 * y / b)] with t hp ht2
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht2
    have hyt : y / t < b := by
      rw [div_lt_iff₀ ht0]
      rw [div_lt_iff₀ hb] at ht2
      linarith
    have : 0 ≤ a₀ - d₀ + (b - y / t) := by linarith
    positivity
  refine (hA.mul (tendsto_one_sub_pow hu hu0 hNB)).congr' ?_
  filter_upwards [hpos, hev] with t hp _
  have hσt : (0 : ℝ) < (N t : ℝ) + 1 := by positivity
  simp only [tailKernelV]
  congr 1
  field_simp

/- **Part 1 of the Poisson limit:** the expected number of first-generation clones whose
rescaled size exceeds `z > 0` tends to `A_1(λ₀, b) u₁ V₀ z^{-α}`. -/
private theorem tendsto_firstClusterIntensity_tail {V₀ a₀ d₀ u₁ b G z : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hz : 0 < z) :
    Tendsto (fun t : ℝ =>
        firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n : ℕ | z < firstScale a₀ d₀ b t * n}) atTop
      (𝓝 (ENNReal.ofReal (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        z ^ (-((a₀ - d₀) / (a₀ - d₀ + b)))))) := by
  have hl : 0 < a₀ - d₀ := by linarith
  have ha₀ : 0 < a₀ := by linarith
  have hSpos : ∀ t, 0 < t → 0 < firstScale a₀ d₀ b t := fun t ht => by
    unfold firstScale
    positivity
  have hS0 : Tendsto (fun t => firstScale a₀ d₀ b t) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + b / (a₀ - d₀)) (a₀ - d₀ + b)
      (by positivity)).congr fun t => ?_
    simp only [firstScale, neg_mul]
  set N : ℝ → ℕ := fun t => ⌊z / firstScale a₀ d₀ b t⌋₊ with hN
  have hσS : Tendsto (fun t => ((N t : ℝ) + 1) * firstScale a₀ d₀ b t) atTop (𝓝 z) := by
    have hup : Tendsto (fun t => z + firstScale a₀ d₀ b t) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.add hS0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have h := Nat.lt_floor_add_one (z / firstScale a₀ d₀ b t)
      rw [div_lt_iff₀ (hSpos t ht)] at h
      simp only [hN]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have h := Nat.floor_le (div_nonneg hz.le (hSpos t ht).le)
      rw [le_div_iff₀ (hSpos t ht)] at h
      simp only [hN]
      nlinarith [hSpos t ht]
  have hσtop : Tendsto (fun t => (N t : ℝ) + 1) atTop atTop := by
    have h := Tendsto.pos_mul_atTop hz hσS (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hS0, by
        filter_upwards [eventually_gt_atTop 0] with t ht
        exact hSpos t ht⟩))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp]
    field_simp [(hSpos t ht).ne']
  have hN1 : ∀ᶠ t in atTop, 1 ≤ N t := by
    filter_upwards [hσtop.eventually_ge_atTop 2] with t ht
    have : (1 : ℝ) ≤ N t := by linarith
    exact_mod_cast this
  have hglue : ∀ t, 0 ≤ t → HasSum (fun n => (if N t < n then (1 : ℝ) else 0) *
      (u₁ * V₀ * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n))
      (u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * (exp ((a₀ - d₀) * t) *
        ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * tailKernel a₀ d₀ (N t) x r)) ∧
      IntervalIntegrable (fun x => g x * (exp ((a₀ - d₀) * t) *
        ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * tailKernel a₀ d₀ (N t) x r)) volume 0 b :=
    fun t ht => hasSum_cluster hd₀ hda hb ht hgm hg (fun n => by split_ifs <;> norm_num)
      (fun n => by split_ifs <;> norm_num) (by unfold tailKernel; fun_prop)
      (fun x hx r hr => hasSum_tailKernel hd₀ hda hx.1 hr.1 (N t))
  have hval : ∀ t, 0 < t → firstClusterIntensity V₀ a₀ d₀ u₁ b g t
      {n : ℕ | z < firstScale a₀ d₀ b t * n} = ENNReal.ofReal (u₁ * V₀ *
        ∫ x in (0 : ℝ)..b, g x * (exp ((a₀ - d₀) * t) *
          ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * tailKernel a₀ d₀ (N t) x r)) := by
    intro t ht
    have hset : {n : ℕ | z < firstScale a₀ d₀ b t * n} = {n | N t < n} := by
      ext n
      simp only [Set.mem_ofPred_eq, hN]
      rw [Nat.floor_lt (div_nonneg hz.le (hSpos t ht).le), div_lt_iff₀ (hSpos t ht), mul_comm]
    have hs := (hglue t ht.le).1
    rw [hset, firstClusterIntensity, Measure.sum_apply _ MeasurableSet.of_discrete, ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by split_ifs <;> norm_num)
        (cluster_nonneg hV₀ hd₀ hda hu₁ hb ht.le hg n)) hs.summable]
    congr 1
    funext n
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hn : N t < n
    · simp [hn]
    · simp [hn]
  set r₀ : ℝ := (a₀ - d₀ + b) / (a₀ + b) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  set α : ℝ := (a₀ - d₀) / (a₀ - d₀ + b) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hγ0 : 0 < (a₀ - d₀) / (a₀ - d₀ + b / 2) := by positivity
  have hc₁ : 0 < (a₀ - d₀) / (2 * (a₀ + b)) := by positivity
  have hlim := tendsto_laplace (l := a₀ - d₀) (C := 1) (G := G) hl hb hgm hg hgc hz
    (σ := fun t => (N t : ℝ) + 1) hσS (Φ := fun t => tailKernel a₀ d₀ (N t))
    (Ψ := fun t => tailKernelV a₀ d₀ (N t)) (Ψ₀ := fun v => r₀ * exp (-(r₀ * v)))
    (D := fun v => (v ^ ((a₀ - d₀) / (a₀ - d₀ + b) - 1) +
      v ^ ((a₀ - d₀) / (a₀ - d₀ + b / 2) - 1)) * exp (-((a₀ - d₀) / (2 * (a₀ + b))) * v))
    (Eventually.of_forall fun t x hx r hr => tailKernel_eq hd₀ hda hx.1 hr.1 (N t))
    (Eventually.of_forall fun t x hx r hr => tailKernel_nonneg hd₀ hda hx.1 hr.1 (N t))
    (Eventually.of_forall fun t x hx r hr => tailKernel_le hd₀ hda hx.1 hr.1 (N t))
    (by filter_upwards [eventually_ge_atTop 0] with t ht using (hglue t ht).2)
    (fun t => by unfold tailKernelV; fun_prop)
    (Eventually.of_forall fun t x hx =>
      continuousOn_tailKernelV hd₀ hda (by linarith [hx.1]) (N t))
    (by
      filter_upwards [hN1] with t hNt x hx v hv
      have hlo : 0 < ((N t : ℝ) + 1) * exp (-((a₀ - d₀ + x) * t)) := by positivity
      exact tailKernelV_bound hd₀ hda hb hx (hlo.trans_le hv.1) hv.2 hNt)
    (fun v hv => by positivity)
    (by
      simp only [add_mul]
      exact (integrableOn_rpow_mul_exp_neg (by linarith) hc₁).add
        (integrableOn_rpow_mul_exp_neg (by linarith) hc₁))
    (fun y hy v hv => tendsto_tailKernelV hd₀ hda hb hy hv hσtop)
  have hK : ∫ v in Ioi 0, v ^ ((a₀ - d₀) / (a₀ - d₀ + b) - 1) * (r₀ * exp (-(r₀ * v))) =
      r₀ * ((1 / r₀) ^ α * Gamma α) := by
    rw [← integral_rpow_mul_exp_neg_mul_Ioi hα0 hr₀0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hα]
    ring
  have hr : r₀ * (1 / r₀) ^ α = r₀ ^ (b / (a₀ - d₀ + b)) := by
    rw [one_div, Real.inv_rpow hr₀0.le, ← Real.rpow_neg hr₀0.le,
      show r₀ * r₀ ^ (-α) = r₀ ^ (1 + -α) by rw [Real.rpow_add hr₀0, Real.rpow_one]]
    congr 1
    simp only [hα]
    field_simp
    ring
  have hconst : u₁ * V₀ * ((g b) / (a₀ - d₀) * z ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) *
      (r₀ * ((1 / r₀) ^ α * Gamma α))) = poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        z ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) := by
    rw [poissonConst, show a₀ - d₀ + b = a₀ - d₀ + b from rfl, ← mul_assoc r₀, hr]
    ring
  rw [hK] at hlim
  rw [← hconst]
  refine (ENNReal.tendsto_ofReal (hlim.const_mul (u₁ * V₀))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (hval t ht).symm

/-! ### The Laplace transform of the first generation -/

/- `E[1 - (1 - ε) ^ X r]` for birth rate `a₀ + x` and death rate `d₀`, in closed form. -/
private noncomputable def lapKernel (a₀ d₀ ε x r : ℝ) : ℝ :=
  (a₀ - d₀ + x) * exp ((a₀ - d₀ + x) * r) * ε /
    ((a₀ + x) * ε * exp ((a₀ - d₀ + x) * r) + (a₀ + x) * (1 - ε) - d₀)

/- The Laplace kernel after the substitution `v = ε⁻¹ e^{-(λ₀ + x) r}`. -/
private noncomputable def lapKernelV (a₀ d₀ ε x v : ℝ) : ℝ :=
  (a₀ - d₀ + x) / ((a₀ + x) + (a₀ - d₀ + x) * v - (a₀ + x) * ε * v)

private theorem hasSum_lapKernel {a₀ d₀ ε x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasSum (fun n => (1 - (1 - ε) ^ n) * prob (a₀ + x) d₀ r n) (lapKernel a₀ d₀ ε x r) := by
  have h := hasSum_laplace hd₀ (by linarith : d₀ < a₀ + x) hr (by linarith : 0 ≤ 1 - ε)
    (by linarith : 1 - ε ≤ 1)
  rw [show a₀ + x - d₀ = a₀ - d₀ + x by ring, sub_sub_cancel] at h
  convert h using 1
  unfold lapKernel
  ring_nf

private theorem lapKernel_den {a₀ d₀ ε x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε) :
    a₀ - d₀ + x ≤ (a₀ + x) * ε * exp ((a₀ - d₀ + x) * r) + (a₀ + x) * (1 - ε) - d₀ := by
  have hE : 1 ≤ exp ((a₀ - d₀ + x) * r) := one_le_exp (mul_nonneg (by linarith) hr)
  have : 0 ≤ (a₀ + x) * ε * (exp ((a₀ - d₀ + x) * r) - 1) :=
    mul_nonneg (mul_nonneg (by linarith) hε0) (by linarith)
  nlinarith

private theorem lapKernel_nonneg {a₀ d₀ ε x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε) : 0 ≤ lapKernel a₀ d₀ ε x r := by
  have := lapKernel_den hd₀ hda hx hr hε0
  have : 0 < a₀ - d₀ + x := by linarith
  unfold lapKernel
  apply div_nonneg (by positivity)
  linarith

private theorem lapKernel_le {a₀ d₀ ε x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε) :
    lapKernel a₀ d₀ ε x r ≤ 1 * exp ((a₀ - d₀ + x) * r) / ε⁻¹ := by
  have hden := lapKernel_den hd₀ hda hx hr hε0
  have hl : 0 < a₀ - d₀ + x := by linarith
  rw [one_mul, div_inv_eq_mul]
  unfold lapKernel
  rw [div_le_iff₀ (by linarith)]
  have hE : 0 < exp ((a₀ - d₀ + x) * r) := exp_pos _
  have : 0 ≤ exp ((a₀ - d₀ + x) * r) * ε := by positivity
  nlinarith

private theorem lapKernel_eq {a₀ d₀ ε x r : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hε0 : 0 < ε) :
    lapKernel a₀ d₀ ε x r = lapKernelV a₀ d₀ ε x (ε⁻¹ * exp (-((a₀ - d₀ + x) * r))) := by
  have hden := lapKernel_den hd₀ hda hx hr hε0.le
  have hl : 0 < a₀ - d₀ + x := by linarith
  have hE : 0 < exp ((a₀ - d₀ + x) * r) := exp_pos _
  unfold lapKernel lapKernelV
  rw [exp_neg]
  have h1 : (a₀ + x) + (a₀ - d₀ + x) * (ε⁻¹ * (exp ((a₀ - d₀ + x) * r))⁻¹) -
      (a₀ + x) * ε * (ε⁻¹ * (exp ((a₀ - d₀ + x) * r))⁻¹) =
        ((a₀ + x) * ε * exp ((a₀ - d₀ + x) * r) + (a₀ + x) * (1 - ε) - d₀) /
          (ε * exp ((a₀ - d₀ + x) * r)) := by
    field_simp
    ring
  rw [h1]
  have : 0 < (a₀ + x) * ε * exp ((a₀ - d₀ + x) * r) + (a₀ + x) * (1 - ε) - d₀ := by linarith
  field_simp

/- The denominator of the substituted Laplace kernel is at least `a₀ + x + λ v / 2`. -/
private theorem lapKernelV_den {a₀ d₀ ε x v : ℝ} (hv : 0 ≤ v)
    (hε : (a₀ + x) * ε ≤ (a₀ - d₀ + x) / 2) :
    a₀ + x + (a₀ - d₀ + x) / 2 * v ≤ (a₀ + x) + (a₀ - d₀ + x) * v - (a₀ + x) * ε * v := by
  nlinarith

private theorem continuousOn_lapKernelV {a₀ d₀ ε x : ℝ} {s : Set ℝ} (hd₀ : 0 ≤ d₀)
    (hda : d₀ < a₀) (hx : 0 ≤ x) (hs : s ⊆ Ici 0) (hε : (a₀ + x) * ε ≤ (a₀ - d₀ + x) / 2) :
    ContinuousOn (lapKernelV a₀ d₀ ε x) s := by
  have hne : ∀ v ∈ s, (a₀ + x) + (a₀ - d₀ + x) * v - (a₀ + x) * ε * v ≠ 0 := fun v hv => by
    have hv0 : 0 ≤ v := hs hv
    have := lapKernelV_den (d₀ := d₀) hv0 hε
    have : 0 < a₀ + x + (a₀ - d₀ + x) / 2 * v := by
      have : 0 ≤ (a₀ - d₀ + x) / 2 * v := mul_nonneg (by linarith) hv0
      linarith
    linarith
  unfold lapKernelV
  exact continuousOn_const.div (by fun_prop) hne

/- Domination of the substituted Laplace kernel on `x ∈ [b / 2, b]`. -/
private theorem lapKernelV_bound {a₀ d₀ b ε x v : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀)
    (hb : 0 < b) (hx : x ∈ Icc (b / 2) b) (hv : 0 < v) (hε : (a₀ + x) * ε ≤ (a₀ - d₀ + x) / 2) :
    0 ≤ lapKernelV a₀ d₀ ε x v ∧
      v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) * lapKernelV a₀ d₀ ε x v ≤
        (Ioc 0 1).indicator (fun v => v ^ ((a₀ - d₀) / (a₀ - d₀ + b) - 1)) v +
          (Ioi 1).indicator (fun v => 2 * v ^ ((a₀ - d₀) / (a₀ - d₀ + b / 2) - 2)) v := by
  have hl : 0 < a₀ - d₀ := by linarith
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hlx : 0 < a₀ - d₀ + x := by linarith
  have hden := lapKernelV_den (d₀ := d₀) hv.le hε
  have hdpos : 0 < (a₀ + x) + (a₀ - d₀ + x) * v - (a₀ + x) * ε * v := by
    have : 0 ≤ (a₀ - d₀ + x) / 2 * v := by positivity
    linarith
  have hΨ0 : 0 ≤ lapKernelV a₀ d₀ ε x v := div_nonneg hlx.le hdpos.le
  have hΨ1 : lapKernelV a₀ d₀ ε x v ≤ 1 := by
    unfold lapKernelV
    rw [div_le_one hdpos]
    have : 0 ≤ (a₀ - d₀ + x) / 2 * v := by positivity
    linarith
  have hΨ2 : lapKernelV a₀ d₀ ε x v ≤ 2 / v := by
    unfold lapKernelV
    rw [div_le_div_iff₀ hdpos hv]
    nlinarith
  refine ⟨hΨ0, ?_⟩
  have he1 : (a₀ - d₀) / (a₀ - d₀ + b) ≤ (a₀ - d₀) / (a₀ - d₀ + x) :=
    div_le_div_of_nonneg_left hl.le hlx (by linarith [hx.2])
  have he2 : (a₀ - d₀) / (a₀ - d₀ + x) ≤ (a₀ - d₀) / (a₀ - d₀ + b / 2) :=
    div_le_div_of_nonneg_left hl.le (by linarith) (by linarith [hx.1])
  have hrp0 := Real.rpow_nonneg hv.le ((a₀ - d₀) / (a₀ - d₀ + x) - 1)
  rcases le_or_gt v 1 with h | h
  · rw [indicator_of_mem (show v ∈ Ioc 0 1 from ⟨hv, h⟩),
      indicator_of_notMem (show v ∉ Ioi 1 from fun h' => absurd h' (not_lt.2 h)), add_zero]
    calc v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) * lapKernelV a₀ d₀ ε x v
        ≤ v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) * 1 := mul_le_mul_of_nonneg_left hΨ1 hrp0
      _ ≤ v ^ ((a₀ - d₀) / (a₀ - d₀ + b) - 1) := by
          rw [mul_one]
          exact Real.rpow_le_rpow_of_exponent_ge hv h (by linarith)
  · rw [indicator_of_notMem (show v ∉ Ioc 0 1 from fun h' => absurd h'.2 (not_le.2 h)),
      indicator_of_mem (show v ∈ Ioi 1 from h), zero_add]
    calc v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) * lapKernelV a₀ d₀ ε x v
        ≤ v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) * (2 / v) := mul_le_mul_of_nonneg_left hΨ2 hrp0
      _ = 2 * v ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 2) := by
          rw [show (a₀ - d₀) / (a₀ - d₀ + x) - 2 = (a₀ - d₀) / (a₀ - d₀ + x) - 1 - 1 by ring,
            Real.rpow_sub_one hv.ne' ((a₀ - d₀) / (a₀ - d₀ + x) - 1)]
          ring
      _ ≤ 2 * v ^ ((a₀ - d₀) / (a₀ - d₀ + b / 2) - 2) := by
          gcongr
          linarith

private theorem integrableOn_lapBound {α γ : ℝ} (hα : 0 < α) (hγ : γ < 1) :
    IntegrableOn (fun v : ℝ => (Ioc (0 : ℝ) 1).indicator (fun v => v ^ (α - 1)) v +
      (Ioi (1 : ℝ)).indicator (fun v => 2 * v ^ (γ - 2)) v) (Ioi 0) := by
  refine Integrable.add ?_ ?_
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := α - 1) (by linarith))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact (h.integrable_indicator measurableSet_Ioc).integrableOn
  · exact (IntegrableOn.integrable_indicator
      ((integrableOn_Ioi_rpow_of_lt (by linarith : γ - 2 < -1) one_pos).const_mul 2)
      measurableSet_Ioi).integrableOn

/- In the window `x = b - y / t`, the substituted Laplace kernel tends to `r₀ / (1 + r₀ v)`
with `r₀ = (λ₀ + b) / (a₀ + b)`. -/
private theorem tendsto_lapKernelV {a₀ d₀ b y v : ℝ} (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀)
    (hb : 0 < b) (hv : 0 < v) {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun t => lapKernelV a₀ d₀ (ε t) (b - y / t) v) atTop
      (𝓝 ((a₀ - d₀ + b) / (a₀ + b) / (1 + (a₀ - d₀ + b) / (a₀ + b) * v))) := by
  have hd : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
  have hab : 0 < a₀ + b := by linarith
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have hden : 0 < (a₀ + b) + (a₀ - d₀ + b) * v - (a₀ + b) * 0 * v := by
    have : 0 < (a₀ - d₀ + b) * v := by positivity
    linarith
  have h : Tendsto (fun t => (a₀ - d₀ + (b - y / t)) / ((a₀ + (b - y / t)) +
      (a₀ - d₀ + (b - y / t)) * v - (a₀ + (b - y / t)) * ε t * v)) atTop
        (𝓝 ((a₀ - d₀ + b) / ((a₀ + b) + (a₀ - d₀ + b) * v - (a₀ + b) * 0 * v))) := by
    refine ((tendsto_const_nhds (x := a₀ - d₀)).add hd).div ?_ hden.ne'
    exact (((tendsto_const_nhds (x := a₀)).add hd).add
      ((((tendsto_const_nhds (x := a₀ - d₀)).add hd).mul_const v))).sub
        ((((tendsto_const_nhds (x := a₀)).add hd).mul hε).mul_const v)
  have e : (a₀ - d₀ + b) / (a₀ + b) / (1 + (a₀ - d₀ + b) / (a₀ + b) * v) =
      (a₀ - d₀ + b) / ((a₀ + b) + (a₀ - d₀ + b) * v - (a₀ + b) * 0 * v) := by
    simp only [mul_zero, zero_mul, sub_zero] at hden ⊢
    have := hden.ne'
    have := hab.ne'
    field_simp
  rw [e]
  unfold lapKernelV
  exact h

/-! ### The constants of the Laplace limit -/

/- `∫_0^∞ e^{-k u} du = 1 / k` for `k > 0`. -/
private theorem integral_exp_neg_mul_Ioi {k : ℝ} (hk : 0 < k) :
    ∫ u in Ioi 0, exp (-(k * u)) = 1 / k := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 hk) 0
  simp only [mul_zero, exp_zero, neg_mul] at h
  rw [h]
  field_simp

/- `∫_0^∞ v^{c - 1} p / (1 + p v) dv = p^{1 - c} Γ(c) Γ(1 - c)` for `0 < c < 1` and `p > 0`,
from `p / (1 + p v) = ∫_0^∞ p e^{-(1 + p v) u} du` and Tonelli's theorem. -/
private theorem integral_rpow_mul_div_one_add {c p : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hp : 0 < p) :
    ∫ v in Ioi 0, v ^ (c - 1) * (p / (1 + p * v)) = p ^ (1 - c) * (Gamma c * Gamma (1 - c)) := by
  set f : ℝ → ℝ → ℝ := fun v u => p * v ^ (c - 1) * exp (-((1 + p * v) * u)) with hf
  have hfm : Measurable (Function.uncurry fun v u => ENNReal.ofReal (f v u)) := by
    simp only [hf, Function.uncurry_def]
    fun_prop
  -- the integral in `u`
  have hu : ∀ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (v ^ (c - 1) * (p / (1 + p * v))) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (f v u) := by
    intro v hv
    have hv0 : 0 < v := hv
    have hk : 0 < 1 + p * v := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      simp only [hf]
      rw [integral_const_mul, integral_exp_neg_mul_Ioi hk]
      field_simp
    · exact ((exp_neg_integrableOn_Ioi 0 hk).congr_fun (fun u _ => by ring_nf)
        measurableSet_Ioi).const_mul _
    · exact Eventually.of_forall fun u => by simp only [hf]; positivity
  -- the integral in `v`
  have hv : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ v in Ioi 0, ENNReal.ofReal (f v u) =
      ENNReal.ofReal (p ^ (1 - c) * Gamma c * (u ^ ((1 - c) - 1) * exp (-(1 * u)))) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hpu : 0 < p * u := by positivity
    have heq : ∀ v, f v u = p * exp (-u) * (v ^ (c - 1) * exp (-(p * u * v))) := fun v => by
      simp only [hf]
      rw [show -((1 + p * v) * u) = -u + -(p * u * v) by ring, exp_add]
      ring
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hc0 hpu, one_div,
        Real.inv_rpow hpu.le, Real.mul_rpow hp.le hu0.le, one_mul,
        show (1 - c) - 1 = -c by ring, Real.rpow_neg hu0.le, Real.rpow_sub hp, Real.rpow_one]
      field_simp
    · exact ((integrableOn_rpow_mul_exp_neg (s := c - 1) (by linarith) hpu).congr_fun
        (fun v _ => by rw [neg_mul]) measurableSet_Ioi).const_mul _
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      have hv0 : 0 < v := hv
      positivity
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun v : ℝ => v ^ (c - 1) * (p / (1 + p * v)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    have hv0 : 0 < v := hv
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop),
    setLIntegral_congr_fun measurableSet_Ioi hu, lintegral_lintegral_swap hfm.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi hv, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [ENNReal.toReal_ofReal]
    · rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by linarith) one_pos]
      simp only [div_one, Real.one_rpow, one_mul]
      ring
    · refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := hu
      have := Real.Gamma_pos_of_pos hc0
      positivity
  · exact ((integrableOn_rpow_mul_exp_neg (s := 1 - c - 1) (by linarith) one_pos).congr_fun
      (fun u _ => by rw [neg_mul]) measurableSet_Ioi).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu
    have := Real.Gamma_pos_of_pos hc0
    positivity

/- `∫ (1 - e^{-θ z}) dμ(z) = A Γ(1 - α) θ^α` for `μ = poissonMeanMeasure A α`, from
`1 - e^{-θ z} = ∫_0^z θ e^{-θ y} dy`, Tonelli's theorem and `μ(y, ∞) = A y^{-α}`. -/
private theorem integral_one_sub_exp_poissonMeanMeasure {A α θ : ℝ} (hA : 0 ≤ A) (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : 0 < θ) :
    ∫ z, (1 - exp (-(θ * z))) ∂(poissonMeanMeasure A α) = A * Gamma (1 - α) * θ ^ α := by
  set μ := poissonMeanMeasure A α with hμ
  have : SFinite μ := by
    rw [hμ, poissonMeanMeasure]
    infer_instance
  have hpos : ∀ᵐ z ∂μ, 0 < z := by
    have h : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))), 0 < z := ae_restrict_mem measurableSet_Ioi
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  set e : ℝ → ENNReal := fun y => ENNReal.ofReal (θ * exp (-(θ * y))) with he
  have hkey : ∀ z, ENNReal.ofReal (1 - exp (-(θ * z))) =
      ∫⁻ y in Ioi 0, (Iio z).indicator e y := by
    intro z
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
    rcases le_or_gt z 0 with hz | hz
    · rw [Ioo_eq_empty (not_lt.2 hz), Measure.restrict_empty, lintegral_zero_measure]
      refine ENNReal.ofReal_eq_zero.2 ?_
      have : 1 ≤ exp (-(θ * z)) := one_le_exp (by nlinarith)
      linarith
    · simp only [he]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hz.le]
        have hd : ∀ y ∈ uIcc 0 z, HasDerivAt (fun y => -exp (-(θ * y))) (θ * exp (-(θ * y))) y := by
          intro y _
          have h1 : HasDerivAt (fun y => -(θ * y)) (-θ) y := by
            have h := (hasDerivAt_id y).const_mul (-θ)
            convert h using 1
            · funext s
              simp
            · simp
          convert h1.exp.neg using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp only [mul_zero, neg_zero, exp_zero]
        ring
      · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
      · exact Eventually.of_forall fun y => by positivity
  have hnn : 0 ≤ᵐ[μ] fun z => 1 - exp (-(θ * z)) := by
    filter_upwards [hpos] with z hz
    have : exp (-(θ * z)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    simp only [Pi.zero_apply]
    linarith
  have hm : Measurable (Function.uncurry fun z y => (Iio z).indicator e y) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hfun : (Function.uncurry fun z y => (Iio z).indicator e y) =
        fun p : ℝ × ℝ => if p.2 < p.1 then e p.2 else 0 := by
      funext p
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_Iio]
    rw [hfun]
    exact Measurable.ite hset (by simp only [he]; fun_prop) measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop), lintegral_congr fun z => hkey z,
    lintegral_lintegral_swap hm.aemeasurable]
  have hy : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ z, (Iio z).indicator e y ∂μ =
      ENNReal.ofReal (A * θ * (y ^ ((1 - α) - 1) * exp (-(θ * y)))) := by
    intro y hy
    have hy0 : 0 < y := hy
    have hfun : (fun z => (Iio z).indicator e y) = (Ioi y).indicator fun _ => e y := by
      funext z
      simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi]
    rw [hfun, lintegral_indicator_const measurableSet_Ioi, hμ, poissonMeanMeasure_Ioi hα0 hA hy0,
      he, ← ENNReal.ofReal_mul (by positivity), show (1 - α) - 1 = -α by ring]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hy, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [ENNReal.toReal_ofReal, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hθ]
    · rw [one_div, Real.inv_rpow hθ.le]
      have h1 : (θ ^ (1 - α))⁻¹ = θ ^ (α - 1) := by
        rw [← Real.rpow_neg hθ.le]
        congr 1
        ring
      have h2 : θ ^ (α - 1) * θ = θ ^ α := by
        rw [← Real.rpow_add_one hθ.ne']
        congr 1
        ring
      rw [h1]
      calc A * θ * (θ ^ (α - 1) * Gamma (1 - α)) = A * Gamma (1 - α) *
          (θ ^ (α - 1) * θ) := by ring
        _ = A * Gamma (1 - α) * θ ^ α := by rw [h2]
    · refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := hy
      positivity
  · exact ((integrableOn_rpow_mul_exp_neg (s := 1 - α - 1) (by linarith) hθ).congr_fun
      (fun y _ => by rw [neg_mul]) measurableSet_Ioi).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hy
    positivity

/- A continuous function with values in `[0, 1]`, as a bounded continuous function. -/
private noncomputable def unitBCF (f : ℝ → ℝ) (hf : Continuous f) (h0 : ∀ v, 0 ≤ f v)
    (h1 : ∀ v, f v ≤ 1) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 fun x y => by
    rw [Real.dist_eq, abs_le]
    constructor <;> simp only [ContinuousMap.coe_mk] <;> linarith [h0 x, h1 x, h0 y, h1 y]

/- A limit in distribution of laws of `S(t) n` with `S(t) ≥ 0` lives on `[0, ∞)`. -/
private theorem ae_nonneg_of_tendsto {V : Measure ℝ} [IsProbabilityMeasure V]
    {ν : ℝ → Measure ℕ} {S : ℝ → ℝ} (hS : ∀ᶠ t in atTop, 0 ≤ S t)
    (hconv : ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t => ∫ n : ℕ, φ (S t * n) ∂(ν t)) atTop
      (𝓝 (∫ v, φ v ∂V))) :
    ∀ᵐ v ∂V, 0 ≤ v := by
  set ψ := unitBCF (fun v => max 0 (min 1 (-v))) (by fun_prop) (fun v => le_max_left _ _)
    (fun v => max_le zero_le_one (min_le_left _ _)) with hψ
  have hψv : ∀ v, ψ v = max 0 (min 1 (-v)) := fun v => rfl
  have h0 : Tendsto (fun t => ∫ n : ℕ, ψ (S t * n) ∂(ν t)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS] with t ht
    have : ∀ n : ℕ, ψ (S t * n) = 0 := fun n => by
      rw [hψv]
      have : 0 ≤ S t * n := mul_nonneg ht (Nat.cast_nonneg n)
      exact max_eq_left (min_le_of_right_le (by linarith))
    simp [this]
  have hint0 : ∫ v, ψ v ∂V = 0 := tendsto_nhds_unique (hconv ψ) h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun v => by rw [hψv]; exact le_max_left _ _)
    (ψ.integrable V)).1 hint0
  filter_upwards [hae] with v hv
  by_contra hneg
  rw [not_le] at hneg
  have h1 : ψ v = 0 := hv
  rw [hψv] at h1
  have : 0 < min 1 (-v) := lt_min one_pos (by linarith)
  have := le_max_right 0 (min 1 (-v))
  linarith

/- **Part 2 of the Poisson limit, analytic half.** For `θ > 0`, the Laplace transform
`∫ e^{-θ S(t) n} d(firstGenerationLaw)(n)` tends to `exp (-A Γ(1 - α) θ^α)`. -/
private theorem tendsto_laplace_firstGenerationLaw {V₀ a₀ d₀ u₁ b G θ : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hθ : 0 < θ) :
    Tendsto (fun t : ℝ => ∫ n : ℕ, exp (-(θ * max (firstScale a₀ d₀ b t * n) 0))
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop
      (𝓝 (exp (-(poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        Gamma (1 - (a₀ - d₀) / (a₀ - d₀ + b)) * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)))))) := by
  have hl : 0 < a₀ - d₀ := by linarith
  have ha₀ : 0 < a₀ := by linarith
  have hSpos : ∀ t, 0 < t → 0 < firstScale a₀ d₀ b t := fun t ht => by
    unfold firstScale
    positivity
  have hS0 : Tendsto (fun t => firstScale a₀ d₀ b t) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + b / (a₀ - d₀)) (a₀ - d₀ + b)
      (by positivity)).congr fun t => ?_
    simp only [firstScale, neg_mul]
  set ε : ℝ → ℝ := fun t => 1 - exp (-(θ * firstScale a₀ d₀ b t)) with hε
  have hεpos : ∀ t, 0 < t → 0 < ε t := fun t ht => by
    have : exp (-(θ * firstScale a₀ d₀ b t)) < 1 :=
      exp_lt_one_iff.2 (by nlinarith [hSpos t ht])
    simp only [hε]
    linarith
  have hε0' : ∀ t, 0 ≤ t → 0 ≤ ε t := fun t ht => by
    have hS : 0 ≤ firstScale a₀ d₀ b t := by
      unfold firstScale
      positivity
    have : exp (-(θ * firstScale a₀ d₀ b t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    simp only [hε]
    linarith
  have hε1 : ∀ t, ε t ≤ 1 := fun t => by
    simp only [hε]
    linarith [exp_pos (-(θ * firstScale a₀ d₀ b t))]
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h := (Real.continuous_exp.tendsto (-(θ * 0))).comp ((hS0.const_mul θ).neg)
    simp only [mul_zero, neg_zero, exp_zero] at h
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_self] at h2
    exact h2
  have hσS : Tendsto (fun t => (ε t)⁻¹ * firstScale a₀ d₀ b t) atTop (𝓝 θ⁻¹) := by
    have hup : Tendsto (fun t => θ⁻¹ + firstScale a₀ d₀ b t) atTop (𝓝 θ⁻¹) := by
      simpa using tendsto_const_nhds.add hS0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [le_inv_mul_iff₀ (hεpos t ht)]
      have h1 : ε t ≤ θ * firstScale a₀ d₀ b t := by
        simp only [hε]
        linarith [Real.one_sub_le_exp_neg (θ * firstScale a₀ d₀ b t)]
      calc ε t * θ⁻¹ ≤ (θ * firstScale a₀ d₀ b t) * θ⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hθ.le)
        _ = firstScale a₀ d₀ b t := by field_simp
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [inv_mul_le_iff₀ (hεpos t ht)]
      have h2 : θ * firstScale a₀ d₀ b t ≤ ε t * (1 + θ * firstScale a₀ d₀ b t) := by
        simp only [hε]
        have h3 := Real.add_one_le_exp (θ * firstScale a₀ d₀ b t)
        have h4 : exp (-(θ * firstScale a₀ d₀ b t)) * exp (θ * firstScale a₀ d₀ b t) = 1 := by
          rw [← exp_add]
          simp
        nlinarith [mul_le_mul_of_nonneg_left h3 (exp_pos (-(θ * firstScale a₀ d₀ b t))).le]
      calc firstScale a₀ d₀ b t = θ⁻¹ * (θ * firstScale a₀ d₀ b t) := by field_simp
        _ ≤ θ⁻¹ * (ε t * (1 + θ * firstScale a₀ d₀ b t)) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hθ.le)
        _ = ε t * (θ⁻¹ + firstScale a₀ d₀ b t) := by field_simp
  have hcs : ∀ t, 0 ≤ t → Summable fun n : ℕ => u₁ * V₀ * ∫ s in (0 : ℝ)..t,
      ∫ x in (0 : ℝ)..b, exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n := by
    intro t ht
    have h := (hasSum_cluster (V₀ := V₀) (u₁ := u₁) hd₀ hda hb ht hgm hg (h := fun _ => 1)
      (fun _ => zero_le_one) (fun _ => le_rfl) (Φ := fun _ _ => 1) measurable_const
      (fun x hx r hr => by simpa using hasSum_prob (by linarith [hx.1]) hd₀ hr.1)).1
    simpa using h.summable
  have hglue : ∀ t, 0 ≤ t → HasSum (fun n => (1 - (1 - ε t) ^ n) *
      (u₁ * V₀ * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n))
      (u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * (exp ((a₀ - d₀) * t) *
        ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * lapKernel a₀ d₀ (ε t) x r)) ∧
      IntervalIntegrable (fun x => g x * (exp ((a₀ - d₀) * t) *
        ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * lapKernel a₀ d₀ (ε t) x r)) volume 0 b :=
    fun t ht => hasSum_cluster hd₀ hda hb ht hgm hg
      (fun n => sub_nonneg.2 (pow_le_one₀ (by linarith [hε1 t]) (by linarith [hε0' t ht])))
      (fun n => by linarith [pow_nonneg (by linarith [hε1 t] : 0 ≤ 1 - ε t) n])
      (by unfold lapKernel; fun_prop)
      (fun x hx r hr => hasSum_lapKernel hd₀ hda hx.1 hr.1 (hε0' t ht) (hε1 t))
  have hlaw : ∀ t, 0 < t → ∫ n : ℕ, exp (-(θ * max (firstScale a₀ d₀ b t * n) 0))
      ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t) = exp (-(u₁ * V₀ * ∫ x in (0 : ℝ)..b,
        g x * (exp ((a₀ - d₀) * t) *
          ∫ r in (0 : ℝ)..t, exp (-((a₀ - d₀) * r)) * lapKernel a₀ d₀ (ε t) x r))) := by
    intro t ht
    have hw0 : 0 ≤ 1 - ε t := by linarith [hε1 t]
    have hw1 : 1 - ε t ≤ 1 := by linarith [hε0' t ht.le]
    have hw : ∀ n : ℕ, exp (-(θ * max (firstScale a₀ d₀ b t * n) 0)) = (1 - ε t) ^ n := by
      intro n
      rw [max_eq_left (mul_nonneg (hSpos t ht).le (Nat.cast_nonneg n))]
      simp only [hε, sub_sub_cancel]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hc0 := cluster_nonneg (V₀ := V₀) (u₁ := u₁) hV₀ hd₀ hda hu₁ hb ht.le hg
    have hcp := integral_pow_compoundPoissonLaw hc0 (hcs t ht.le) hw0 hw1
    have hwc : Summable fun n : ℕ => (1 - ε t) ^ n * (u₁ * V₀ * ∫ s in (0 : ℝ)..t,
        ∫ x in (0 : ℝ)..b, exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n) :=
      (hcs t ht.le).of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hw0 n) (hc0 n))
        (fun n => mul_le_of_le_one_left (hc0 n) (pow_le_one₀ hw0 hw1))
    have hdiff := ((hcs t ht.le).hasSum.sub hwc.hasSum).unique (by
      convert (hglue t ht.le).1 using 1
      funext n
      ring)
    calc ∫ n : ℕ, exp (-(θ * max (firstScale a₀ d₀ b t * n) 0))
          ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)
        = ∫ n : ℕ, (1 - ε t) ^ n ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t) :=
          integral_congr_ae (Eventually.of_forall hw)
      _ = _ := hcp
      _ = _ := by rw [hdiff]
  set r₀ : ℝ := (a₀ - d₀ + b) / (a₀ + b) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  set α : ℝ := (a₀ - d₀) / (a₀ - d₀ + b) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hγ1 : (a₀ - d₀) / (a₀ - d₀ + b / 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hεsmall : ∀ᶠ t in atTop, (a₀ + b) * ε t ≤ (a₀ - d₀) / 2 := by
    have hpos : (0 : ℝ) < (a₀ - d₀) / 2 / (a₀ + b) := by positivity
    filter_upwards [hε0.eventually (gt_mem_nhds hpos)] with t ht
    rw [lt_div_iff₀ (by positivity)] at ht
    linarith
  have hεx : ∀ᶠ t in atTop, 0 ≤ t → ∀ x ∈ Icc (b / 2) b,
      (a₀ + x) * ε t ≤ (a₀ - d₀ + x) / 2 := by
    filter_upwards [hεsmall] with t ht ht0 x hx
    have := hε0' t ht0
    nlinarith [hx.1, hx.2]
  have hlim := tendsto_laplace (l := a₀ - d₀) (C := 1) (G := G) hl hb hgm hg hgc
    (inv_pos.2 hθ) (σ := fun t => (ε t)⁻¹) hσS (Φ := fun t => lapKernel a₀ d₀ (ε t))
    (Ψ := fun t => lapKernelV a₀ d₀ (ε t)) (Ψ₀ := fun v => r₀ / (1 + r₀ * v))
    (D := fun v => (Ioc (0 : ℝ) 1).indicator (fun v => v ^ ((a₀ - d₀) / (a₀ - d₀ + b) - 1)) v +
      (Ioi (1 : ℝ)).indicator (fun v => 2 * v ^ ((a₀ - d₀) / (a₀ - d₀ + b / 2) - 2)) v)
    (by
      filter_upwards [eventually_gt_atTop 0] with t ht x hx r hr
      exact lapKernel_eq hd₀ hda hx.1 hr.1 (hεpos t ht))
    (by
      filter_upwards [eventually_ge_atTop 0] with t ht x hx r hr
      exact lapKernel_nonneg hd₀ hda hx.1 hr.1 (hε0' t ht))
    (by
      filter_upwards [eventually_ge_atTop 0] with t ht x hx r hr
      exact lapKernel_le hd₀ hda hx.1 hr.1 (hε0' t ht))
    (by filter_upwards [eventually_ge_atTop 0] with t ht using (hglue t ht).2)
    (fun t => by unfold lapKernelV; fun_prop)
    (by
      filter_upwards [hεx, eventually_gt_atTop 0] with t hεt ht x hx
      have hlo : 0 < (ε t)⁻¹ * exp (-((a₀ - d₀ + x) * t)) := by
        have := hεpos t ht
        positivity
      exact continuousOn_lapKernelV hd₀ hda (by linarith [hx.1])
        (fun v hv => le_of_lt (hlo.trans_le hv.1)) (hεt ht.le x hx))
    (by
      filter_upwards [hεx, eventually_gt_atTop 0] with t hεt ht x hx v hv
      have hlo : 0 < (ε t)⁻¹ * exp (-((a₀ - d₀ + x) * t)) := by
        have := hεpos t ht
        positivity
      exact lapKernelV_bound hd₀ hda hb hx (hlo.trans_le hv.1) (hεt ht.le x hx))
    (fun v _ => add_nonneg
      (indicator_nonneg (fun w (hw : w ∈ Ioc (0 : ℝ) 1) => Real.rpow_nonneg (le_of_lt hw.1) _) _)
      (indicator_nonneg (fun w (hw : w ∈ Ioi (1 : ℝ)) => mul_nonneg zero_le_two
        (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hw)) _)) _))
    (integrableOn_lapBound hα0 hγ1)
    (fun y _ v hv => tendsto_lapKernelV (y := y) hd₀ hda hb hv hε0)
  have hK := integral_rpow_mul_div_one_add hα0 hα1 hr₀0
  rw [hK] at hlim
  have hconst : u₁ * V₀ * (g b / (a₀ - d₀) * θ⁻¹ ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) *
      (r₀ ^ (1 - α) * (Gamma α * Gamma (1 - α)))) =
      poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ * Gamma (1 - α) * θ ^ α := by
    have h1 : θ⁻¹ ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) = θ ^ α := by
      rw [Real.rpow_neg (inv_nonneg.2 hθ.le), Real.inv_rpow hθ.le, inv_inv]
    have h2 : r₀ ^ (1 - α) = r₀ ^ (b / (a₀ - d₀ + b)) := by
      congr 1
      simp only [hα]
      field_simp
      ring
    rw [h1, h2, poissonConst]
    ring
  have hfin := ((Real.continuous_exp.tendsto _).comp
    ((hlim.const_mul (u₁ * V₀)).neg))
  rw [hconst] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp]
  exact (hlaw t ht).symm

/-- **Poisson point-process limit of the first generation (Theorem 3).** Under the hypotheses
of `firstGeneration_laplace_limit` (`V₀ > 0`, `0 ≤ d₀ < a₀`, `u₁ > 0`, `b > 0`, `g` measurable
with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b` from the left, `g(b) > 0`), write
`λ₀ = a₀ - d₀`, `α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t`,
`A = poissonConst (g b) a₀ λ₀ b · u₁ · V₀` and `η_t = firstClusterIntensity V₀ a₀ d₀ u₁ b g t`
for the intensity of the first-generation clone sizes. Then:

* for every `z > 0`, the expected number `η_t {n | z < S(t) n}` of clones contributing more
  than `z` to `S(t) Z₁(t)` tends to `A z^{-α}`;
* every probability law `V₁` on `ℝ` to which `S(t) Z₁(t)` converges in distribution (tested
  against bounded continuous functions) has, for every `θ ≥ 0`, the Laplace transform
  `∫ e^{-θ v} dV₁(v) = exp(-∫ (1 - e^{-θ z}) dμ(z))` of the sum of the points of a Poisson
  process with mean measure `μ = poissonMeanMeasure A α`, for which `μ(z, ∞) = A z^{-α}`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 3; proof and the constant `A_1(λ₀, b)` in Section 3. -/
public theorem firstGeneration_poisson_limit {V₀ a₀ d₀ u₁ b G : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hgb : 0 < g b) :
    (∀ z : ℝ, 0 < z → Tendsto (fun t : ℝ =>
        firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n : ℕ | z < firstScale a₀ d₀ b t * n}) atTop
      (𝓝 (ENNReal.ofReal (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        z ^ (-((a₀ - d₀) / (a₀ - d₀ + b))))))) ∧
    ∀ V : Measure ℝ, IsProbabilityMeasure V →
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (∫ v, φ v ∂V))) →
      ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-∫ z, (1 - exp (-(θ * z)))
        ∂(poissonMeanMeasure (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀)
          ((a₀ - d₀) / (a₀ - d₀ + b))))
    := by
  have hl : 0 < a₀ - d₀ := by linarith
  refine ⟨fun z hz => tendsto_firstClusterIntensity_tail hV₀ hd₀ hda hu₁ hb hgm hg hgc hz, ?_⟩
  intro V hV hconv θ hθ
  rcases hθ.eq_or_lt with rfl | hθpos
  · simp
  have hα0 : 0 < (a₀ - d₀) / (a₀ - d₀ + b) := by positivity
  have hα1 : (a₀ - d₀) / (a₀ - d₀ + b) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hA : 0 ≤ poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ := by
    unfold poissonConst
    have := Real.Gamma_pos_of_pos hα0
    have := Real.rpow_nonneg (div_nonneg (by linarith : 0 ≤ a₀ - d₀ + b)
      (by linarith : 0 ≤ a₀ + b)) (b / (a₀ - d₀ + b))
    have := div_nonneg hgb.le hl.le
    positivity
  have hsupp : ∀ᵐ v ∂V, 0 ≤ v := by
    refine ae_nonneg_of_tendsto (S := fun t => firstScale a₀ d₀ b t) ?_ hconv
    filter_upwards [eventually_ge_atTop 0] with t ht
    unfold firstScale
    positivity
  set φ := unitBCF (fun v => exp (-(θ * max v 0))) (by fun_prop) (fun v => (exp_pos _).le)
    (fun v => exp_le_one_iff.2 (by nlinarith [le_max_right v 0])) with hφ
  have hφv : ∀ v, φ v = exp (-(θ * max v 0)) := fun v => rfl
  have h1 := hconv φ
  have h2 : Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
      ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop
      (𝓝 (exp (-(poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        Gamma (1 - (a₀ - d₀) / (a₀ - d₀ + b)) * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)))))) := by
    simp only [hφv]
    exact tendsto_laplace_firstGenerationLaw hV₀ hd₀ hda hu₁ hb hgm hg hgc hθpos
  calc ∫ v, exp (-(θ * v)) ∂V = ∫ v, φ v ∂V := by
        refine integral_congr_ae ?_
        filter_upwards [hsupp] with v hv
        rw [hφv, max_eq_left hv]
    _ = _ := tendsto_nhds_unique h1 h2
    _ = _ := by rw [integral_one_sub_exp_poissonMeanMeasure hA hα0 hα1 hθpos]

end WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted
