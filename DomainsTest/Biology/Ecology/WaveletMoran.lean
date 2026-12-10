/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.WaveletMoran
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for wavelet Moran attribution

Two locations with different phases and four orthogonal temporal patterns test positive
and zero synchrony, residual error, exact attribution, coefficient rescaling, strict
reinforcement and cancellation, and a finite two-driver phase ensemble.

Source: L. W. Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than
its top-down and climatic parts: interacting Moran effects on phytoplankton in British
seas", PLoS Computational Biology 15 (2019), e1006744, Methods Eq. 2, Appendix S14 theorem 1,
Appendix S17 theorem 2, and Results Figs. 1 and 3,
https://doi.org/10.1371/journal.pcbi.1006744.
-/

namespace DomainsTest.Biology.Ecology.WaveletMoran

open WantedExt.Biology.WaveletMoranWanted
open scoped BigOperators

private def location (n : Fin 2) : ℂ := if n = 0 then 1 else Complex.I

private def alternating (t : Fin 4) : ℂ := if t = 0 ∨ t = 2 then 1 else -1

private def residualPattern (n : Fin 2) (t : Fin 4) : ℂ :=
  if n = 0 then (if t = 0 ∨ t = 1 then 1 else -1)
  else (if t = 0 ∨ t = 3 then 1 else -1)

private def drivers (_ : Fin 2) (n : Fin 2) (_ : Fin 4) : ℂ := location n

private def additional (e : Fin 2 → ℂ) (n : Fin 2) (t : Fin 4) : ℂ :=
  e n * alternating t

private def residual (r : Fin 2 → ℂ) (n : Fin 2) (t : Fin 4) : ℂ :=
  r n * residualPattern n t

private def response (a : ℂ) (e r : Fin 2 → ℂ) (n : Fin 2) (t : Fin 4) : ℂ :=
  a * location n + additional e n t + residual r n t

private lemma driver_normalized (k : Fin 2) : power (drivers k) = 1 := by
  norm_num [power, drivers, location, Fin.sum_univ_succ]

private lemma model_value (β : Fin 2 → ℂ) (c : ℝ) (n : Fin 2) (t : Fin 4) :
    driverModel drivers β c n t = ((c : ℂ) * (β 0 + β 1)) * location n := by
  simp [driverModel, drivers, Fin.sum_univ_succ]
  ring

private lemma model_normalized (β : Fin 2 → ℂ) (c : ℝ)
    (h : (c : ℂ) * (β 0 + β 1) = 1) : power (driverModel drivers β c) = 1 := by
  simpa only [power, model_value, h, one_mul, drivers] using driver_normalized 0

private lemma model_additional (β : Fin 2 → ℂ) (c : ℝ) (e : Fin 2 → ℂ)
    (n m : Fin 2) : timeCross (driverModel drivers β c n) (additional e m) = 0 := by
  simp [timeCross, model_value, additional, alternating, Fin.sum_univ_succ]

private lemma model_residual (β : Fin 2 → ℂ) (c : ℝ) (r : Fin 2 → ℂ)
    (n m : Fin 2) : timeCross (driverModel drivers β c n) (residual r m) = 0 := by
  fin_cases m <;>
    simp [timeCross, model_value, residual, residualPattern, Fin.sum_univ_succ]

private lemma additional_residual (e r : Fin 2 → ℂ) (n m : Fin 2) :
    timeCross (additional e n) (residual r m) = 0 := by
  fin_cases m <;>
    simp [timeCross, additional, alternating, residual, residualPattern,
      Fin.sum_univ_succ]

private lemma residual_spatial (r : Fin 2 → ℂ) (n m : Fin 2) (h : n ≠ m) :
    timeCross (residual r n) (residual r m) = 0 := by
  fin_cases n <;> fin_cases m <;>
    simp_all [timeCross, residual, residualPattern, Fin.sum_univ_succ]

private lemma candidate_power (β : Fin 2 → ℂ) (c : ℝ) :
    power (driverModel drivers β c) = Complex.normSq ((c : ℂ) * (β 0 + β 1)) := by
  simp [power, model_value, location, Fin.sum_univ_succ, Complex.normSq_mul]
  ring

private lemma response_cross (a : ℂ) (e r : Fin 2 → ℂ) (b : ℂ) :
    (2 : ℂ)⁻¹ * ∑ n, timeCross (response a e r n) (fun _ => b * location n) =
      a * star b := by
  simp [timeCross, response, additional, alternating, residual, residualPattern,
    location, Fin.sum_univ_succ]
  ring_nf
  simp
  ring

private lemma fitted (a : ℂ) (e r : Fin 2 → ℂ) (β : Fin 2 → ℂ) (c : ℝ)
    (hβ : (c : ℂ) * (β 0 + β 1) = 1) (hp : power (response a e r) = 1) :
    ∀ (γ : Fin 2 → ℂ) (d : ℝ), 0 < d → power (driverModel drivers γ d) = 1 →
      Complex.normSq (spatialCoherence (response a e r) (driverModel drivers γ d)) ≤
        Complex.normSq (spatialCoherence (response a e r) (driverModel drivers β c)) := by
  intro γ d _ hγ
  have hm := model_normalized β c hβ
  have hs : ∀ γ d, spatialCoherence (response a e r) (driverModel drivers γ d) =
      (a * star ((d : ℂ) * (γ 0 + γ 1))) /
        (Real.sqrt (power (response a e r) * power (driverModel drivers γ d)) : ℂ) := by
    intro γ d
    have hv : driverModel drivers γ d =
        fun n (_ : Fin 4) => ((d : ℂ) * (γ 0 + γ 1)) * location n := by
      funext n t
      exact model_value γ d n t
    unfold spatialCoherence
    rw [hv]
    congr 1
    exact response_cross a e r ((d : ℂ) * (γ 0 + γ 1))
  rw [hs, hs, hp, hγ, hm]
  simp only [mul_one, Real.sqrt_one, Complex.ofReal_one, div_one, hβ, star_one,
    mul_one, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  rw [candidate_power, Complex.normSq_mul] at hγ
  rw [hγ, mul_one]

private theorem fixture (a : ℂ) (e r : Fin 2 → ℂ) (β : Fin 2 → ℂ) (c : ℝ)
    (hc : 0 < c) (hβ : (c : ℂ) * (β 0 + β 1) = 1)
    (hp : power (response a e r) = 1) :
    let model := driverModel drivers β c
    let coherence := spatialCoherence (response a e r) model
    let A := attributableSynchrony (response a e r) model
    (∀ k, β k = (‖β k‖ : ℂ) * Complex.exp ((Complex.arg (β k) : ℂ) * Complex.I))
    ∧ coherence = a
    ∧ 0 ≤ ‖coherence‖ ∧ ‖coherence‖ ≤ 1
    ∧ synchrony (response a e r) = A + synchrony (additional e) + power (residual r) / (2 : ℝ)
    ∧ 0 ≤ power (residual r) / (2 : ℝ) ∧ power (residual r) / (2 : ℝ) ≤ (2 : ℝ)⁻¹
    ∧ ((additional e) = 0 → |synchrony (response a e r) - A| ≤ (2 : ℝ)⁻¹)
    ∧ ((additional e) = 0 → power (residual r) = 0 → synchrony (response a e r) = A)
    ∧ (0 < synchrony (additional e) → A < synchrony (response a e r))
    ∧ (0 < synchrony (response a e r) →
      0 ≤ explainedFraction (response a e r) model ∧ explainedFraction (response a e r) model ≤ 1
      ∧ explainedFraction (response a e r) model =
        1 - (synchrony (additional e) + power (residual r) / (2 : ℝ)) / synchrony (response a e r))
    ∧ (synchrony (response a e r) = 0 → explainedFraction (response a e r) model = 0)
    ∧ (∀ t, meanField model t = (c : ℂ) * ∑ k, β k * meanField (drivers k) t)
    ∧ synchrony model = c ^ 2 *
      ((∑ k, Complex.normSq (β k) * synchrony (drivers k)) +
        ∑ k, ∑ l ∈ Finset.univ.erase k, interaction drivers β k l)
    ∧ (∀ (z : ℂ), z ≠ 0 →
      let scaledModel := driverModel drivers (fun k => z * β k) (c / ‖z‖)
      0 < c / ‖z‖ ∧ power scaledModel = 1
      ∧ (∀ n t, scaledModel n t = (z / (‖z‖ : ℂ)) * model n t)
      ∧ synchrony scaledModel = synchrony model
      ∧ Complex.normSq (spatialCoherence (response a e r) scaledModel) = Complex.normSq coherence)
    ∧ (∀ (k l : Fin 2) (q : Fin 4 → ℝ), k ≠ l →
      (∀ t, β k * meanField (drivers k) t = (q t : ℂ) * (β l * meanField (drivers l) t)) →
      ((∀ t, 0 ≤ q t) → 0 ≤ interaction drivers β k l)
      ∧ ((∀ t, q t ≤ 0) → interaction drivers β k l ≤ 0)
      ∧ ((∀ t, 0 ≤ q t) → (∃ t, 0 < q t ∧ β l * meanField (drivers l) t ≠ 0) →
        0 < interaction drivers β k l)
      ∧ ((∀ t, q t ≤ 0) → (∃ t, q t < 0 ∧ β l * meanField (drivers l) t ≠ 0) →
        interaction drivers β k l < 0))
    ∧ (∀ (Q : ℕ), 0 < Q → ∀ (phase : Fin Q → Fin 2 → ℂ),
      (∀ j k, ‖phase j k‖ = 1) →
      (∀ k l, k ≠ l → (Q : ℂ)⁻¹ * ∑ j, phase j k * star (phase j l) = 0) →
      ((∀ k l, k ≠ l → (Q : ℝ)⁻¹ *
          ∑ j, interaction drivers (fun k => phase j k * β k) k l = 0)
        ∧ (Q : ℝ)⁻¹ * ∑ j, synchrony (driverModel drivers (fun k => phase j k * β k) c) =
          c ^ 2 * ∑ k, Complex.normSq (β k) * synchrony (drivers k)))
    :=
  wavelet_moran (by decide) (by decide) (by decide) (response a e r) drivers β c hc
    hp driver_normalized (model_normalized β c hβ) (fitted a e r β c hβ hp)
    a (additional e) (residual r)
    (fun n t => by simp only [response, model_value, hβ, one_mul])
    (model_additional β c e) (model_residual β c r) (additional_residual e r)
    (residual_spatial r)

private noncomputable def reinforcing (_ : Fin 2) : ℂ := 1 / 2

private noncomputable def cancelling (k : Fin 2) : ℂ := if k = 0 then 1 else -1 / 2

private noncomputable def noiseCoefficient (_ : Fin 2) : ℂ := (1 + Complex.I) / 2

private lemma reinforcing_model : (1 : ℂ) * (reinforcing 0 + reinforcing 1) = 1 := by
  norm_num [reinforcing]

private lemma cancelling_model : (2 : ℂ) * (cancelling 0 + cancelling 1) = 1 := by
  norm_num [cancelling]

private lemma positive_power :
    power (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient) = 1 := by
  norm_num [power, response, additional, alternating, residual, residualPattern,
    location, noiseCoefficient, Fin.sum_univ_succ, Complex.normSq_apply]

private lemma residual_power :
    power (response ((1 + Complex.I) / 2) 0 noiseCoefficient) = 1 := by
  norm_num [power, response, additional, alternating, residual, residualPattern,
    location, noiseCoefficient, Fin.sum_univ_succ, Complex.normSq_apply]

private lemma exact_power : power (response Complex.I 0 0) = 1 := by
  norm_num [power, response, additional, residual, location, Fin.sum_univ_succ]

private def zeroAdditional (n : Fin 2) : ℂ := if n = 0 then 1 else -1

private lemma zero_power : power (response 0 zeroAdditional 0) = 1 := by
  norm_num [power, response, additional, alternating, residual, location,
    zeroAdditional, Fin.sum_univ_succ]

example :
    synchrony (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient) = 5 / 8 ∧
      explainedFraction (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient)
        (driverModel drivers reinforcing 1) = 1 / 5 ∧
      attributableSynchrony (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient)
        (driverModel drivers reinforcing 1) <
          synchrony (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient) := by
  have h := fixture (1 / 2) (fun _ => 1 / 2) noiseCoefficient reinforcing 1
    (by norm_num) reinforcing_model positive_power
  rcases h with ⟨_, hco, _, _, hs, _, _, _, _, hstrict, hf, _, _, _, _, _, _⟩
  have he : synchrony (additional (fun _ => 1 / 2)) = 1 / 4 := by
    norm_num [synchrony, meanField, additional, alternating, Fin.sum_univ_succ]
  have hn : power (residual noiseCoefficient) = 1 / 2 := by
    norm_num [power, residual, residualPattern, noiseCoefficient,
      Fin.sum_univ_succ, Complex.normSq_apply]
  have hm : synchrony (driverModel drivers reinforcing 1) = 1 / 2 := by
    norm_num [synchrony, meanField, model_value, reinforcing, location,
      Fin.sum_univ_succ, Complex.normSq_apply]
  have hA : attributableSynchrony
      (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient)
      (driverModel drivers reinforcing 1) = 1 / 8 := by
    norm_num [attributableSynchrony, hco, hm]
  have hS : synchrony (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient) = 5 / 8 := by
    norm_num [hA, he, hn] at hs
    exact hs
  refine ⟨hS, ?_, hstrict (by rw [he]; norm_num)⟩
  have hp : 0 < synchrony (response (1 / 2) (fun _ => 1 / 2) noiseCoefficient) := by
    rw [hS]
    norm_num
  have hformula := (hf hp).2.2
  norm_num [hS, he, hn] at hformula
  exact hformula

example :
    |synchrony (response ((1 + Complex.I) / 2) 0 noiseCoefficient) -
      attributableSynchrony (response ((1 + Complex.I) / 2) 0 noiseCoefficient)
        (driverModel drivers reinforcing 1)| = 1 / 4 ∧
      |synchrony (response ((1 + Complex.I) / 2) 0 noiseCoefficient) -
        attributableSynchrony (response ((1 + Complex.I) / 2) 0 noiseCoefficient)
          (driverModel drivers reinforcing 1)| ≤ 1 / 2 := by
  have h := fixture ((1 + Complex.I) / 2) 0 noiseCoefficient reinforcing 1
    (by norm_num) reinforcing_model residual_power
  rcases h with ⟨_, _, _, _, hs, hn, _, happrox, _, _, _, _, _, _, _, _, _⟩
  have he : additional (0 : Fin 2 → ℂ) = 0 := by
    funext n t
    simp [additional]
  have hp : power (residual noiseCoefficient) = 1 / 2 := by
    norm_num [power, residual, residualPattern, noiseCoefficient,
      Fin.sum_univ_succ, Complex.normSq_apply]
  have herror := happrox he
  refine ⟨?_, by simpa using herror⟩
  have hz : synchrony (additional (0 : Fin 2 → ℂ)) = 0 := by
    simp [he, synchrony, meanField]
  rw [hz, hp] at hs
  norm_num at hs
  rw [hs, add_sub_cancel_left]
  norm_num

example :
    synchrony (response Complex.I 0 0) =
      attributableSynchrony (response Complex.I 0 0) (driverModel drivers reinforcing 1) ∧
      synchrony (response Complex.I 0 0) = 1 / 2 := by
  have h := fixture Complex.I 0 0 reinforcing 1 (by norm_num) reinforcing_model exact_power
  rcases h with ⟨_, _, _, _, _, _, _, _, he, _, _, _, _, _, _, _, _⟩
  refine ⟨he (by funext n t; simp [additional]) (by simp [power, residual]), ?_⟩
  norm_num [synchrony, meanField, response, additional, residual, location,
    Fin.sum_univ_succ, Complex.normSq_apply]

example :
    synchrony (response 0 zeroAdditional 0) = 0 ∧
      explainedFraction (response 0 zeroAdditional 0) (driverModel drivers reinforcing 1) = 0 := by
  have h := fixture 0 zeroAdditional 0 reinforcing 1
    (by norm_num) reinforcing_model zero_power
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hz, _, _, _, _, _⟩
  have hs : synchrony (response 0 zeroAdditional 0) = 0 := by
    norm_num [synchrony, meanField, response, additional, alternating, residual,
      zeroAdditional, location, Fin.sum_univ_succ]
  exact ⟨hs, hz hs⟩

example :
    let scaled := driverModel drivers (fun k => (1 + Complex.I) * reinforcing k)
      (1 / ‖(1 + Complex.I : ℂ)‖)
    power scaled = 1 ∧ synchrony scaled = 1 / 2 ∧
      Complex.normSq (spatialCoherence (response Complex.I 0 0) scaled) = 1 := by
  have h := fixture Complex.I 0 0 reinforcing 1 (by norm_num) reinforcing_model exact_power
  rcases h with ⟨_, hc, _, _, _, _, _, _, _, _, _, _, _, _, hscale, _, _⟩
  have hz : (1 + Complex.I : ℂ) ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    norm_num at hr
  rcases hscale (1 + Complex.I) hz with ⟨_, hp, _, hs, hh⟩
  have hm : synchrony (driverModel drivers reinforcing 1) = 1 / 2 := by
    norm_num [synchrony, meanField, model_value, reinforcing, location,
      Fin.sum_univ_succ, Complex.normSq_apply]
  exact ⟨hp, hs.trans hm, by simpa only [hc, Complex.normSq_I] using hh⟩

example : 0 ≤ interaction drivers reinforcing 0 1 ∧
    0 < interaction drivers reinforcing 0 1 := by
  have h := fixture Complex.I 0 0 reinforcing 1 (by norm_num) reinforcing_model exact_power
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsign, _⟩
  have hs := hsign 0 1 (fun _ => 1) (by decide)
    (by intro t; simp [reinforcing, meanField, drivers])
  refine ⟨hs.1 (by intro t; norm_num), hs.2.2.1 (by intro t; norm_num) ?_⟩
  refine ⟨0, by norm_num, ?_⟩
  intro he
  have hr := congrArg Complex.re he
  norm_num [reinforcing, meanField, drivers, location, Fin.sum_univ_succ] at hr

example : interaction drivers cancelling 0 1 ≤ 0 ∧
    interaction drivers cancelling 0 1 < 0 := by
  have h := fixture Complex.I 0 0 cancelling 2 (by norm_num) cancelling_model exact_power
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsign, _⟩
  have hs := hsign 0 1 (fun _ => -2) (by decide) (by
    intro t
    norm_num [cancelling, meanField, drivers]
    ring)
  refine ⟨hs.2.1 (by intro t; norm_num), hs.2.2.2 (by intro t; norm_num) ?_⟩
  refine ⟨0, by norm_num, ?_⟩
  intro he
  have hr := congrArg Complex.re he
  norm_num [cancelling, meanField, drivers, location, Fin.sum_univ_succ] at hr

private def phase (j k : Fin 2) : ℂ := if j = 1 ∧ k = 1 then -1 else 1

example :
    (2 : ℝ)⁻¹ * ∑ j, synchrony
      (driverModel drivers (fun k => phase j k * reinforcing k) 1) = 1 / 4 ∧
      (∀ k l : Fin 2, k ≠ l → (2 : ℝ)⁻¹ *
        ∑ j, interaction drivers (fun k => phase j k * reinforcing k) k l = 0) := by
  have h := fixture Complex.I 0 0 reinforcing 1 (by norm_num) reinforcing_model exact_power
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hensemble⟩
  have hu : ∀ j k, ‖phase j k‖ = 1 := by
    intro j k
    fin_cases j <;> fin_cases k <;> norm_num [phase]
  have ho : ∀ k l, k ≠ l → (2 : ℂ)⁻¹ * ∑ j, phase j k * star (phase j l) = 0 := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [phase, Fin.sum_univ_succ]
  rcases hensemble 2 (by decide) phase hu ho with ⟨hi, hs⟩
  have hm : ∀ k, synchrony (drivers k) = 1 / 2 := by
    intro k
    norm_num [synchrony, meanField, drivers, location, Fin.sum_univ_succ, Complex.normSq_apply]
  refine ⟨hs.trans ?_, hi⟩
  norm_num [reinforcing, hm, Fin.sum_univ_succ]

end DomainsTest.Biology.Ecology.WaveletMoran
