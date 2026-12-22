/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CaseReproductionNumber
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Tests for case and instantaneous reproduction numbers

Corollaries of `caseReproduction_eq_forwardAverage` in the continuous setting; a concrete
continuous instance with exponential generation-time density, exponential incidence and constant
instantaneous factor, where both reproduction numbers equal `1 + r` and the Euler–Lotka
`reproductionNumber` of the generation-interval measure agrees with the exponential law; and
concrete binned instances with single-lag generation mass, constant infectiousness factor `3` and
exponentially growing incidence, where both binned reproduction numbers equal `3`, and with
two-lag generation mass, constant factor `8 / 3` and doubling incidence, where both equal `8 / 3`.

Sources: C. Fraser, *Estimating individual and household reproduction numbers in
an emerging epidemic*, PLoS ONE (2007), Methods, equations (1)–(12) and (22)–(39),
https://doi.org/10.1371/journal.pone.0000758; J. Wallinga and M. Lipsitch,
*How generation intervals shape the relationship between growth rates and
reproductive numbers*, Proceedings of the Royal Society B (2007), equation (2.9),
https://doi.org/10.1098/rspb.2006.3754.
-/

namespace DomainsTest.Biology.CaseReproductionNumber

open MeasureTheory Set WantedExt.Biology.Epidemiology

theorem continuous_forwardAverage_quotient (I Φ w : ℝ → ℝ) (β : ℝ → ℝ → ℝ)
    (hI : ∀ t, 0 ≤ I t)
    (hβ : ∀ t τ, 0 ≤ τ → 0 ≤ β t τ)
    (hw : ∀ τ, 0 ≤ τ → 0 ≤ w τ)
    (hw_integrable : IntegrableOn w (Ici (0 : ℝ)))
    (hw_mass : ∫ τ in Ici (0 : ℝ), w τ = 1)
    (hseparable : ∀ t τ, 0 ≤ τ → β t τ = Φ t * w τ)
    (hpast : ∀ t, IntegrableOn (fun τ => I (t - τ) * w τ) (Ici (0 : ℝ)))
    (hforward : ∀ t, IntegrableOn (fun τ => β (t + τ) τ) (Ici (0 : ℝ)))
    (hrenewal : ∀ t, I t = ∫ τ in Ici (0 : ℝ), β t τ * I (t - τ))
    (hpos : ∀ t, 0 < totalInfectivity I w t) (t : ℝ) :
    caseReproduction β t =
      ∫ τ in Ici (0 : ℝ), (I (t + τ) / totalInfectivity I w (t + τ)) * w τ := by
  obtain ⟨-, hquot, havg, -⟩ := caseReproduction_eq_forwardAverage.1 I Φ w β
    hI hβ hw hw_integrable hw_mass hseparable hpast hforward hrenewal
  rw [havg t]
  refine integral_congr_ae ?_
  filter_upwards with τ
  rw [hquot (t + τ) (hpos (t + τ))]

theorem continuous_reproduction_const_of_exponential (I Φ w : ℝ → ℝ) (β : ℝ → ℝ → ℝ)
    (hI : ∀ t, 0 ≤ I t)
    (hβ : ∀ t τ, 0 ≤ τ → 0 ≤ β t τ)
    (hw : ∀ τ, 0 ≤ τ → 0 ≤ w τ)
    (hw_integrable : IntegrableOn w (Ici (0 : ℝ)))
    (hw_mass : ∫ τ in Ici (0 : ℝ), w τ = 1)
    (hseparable : ∀ t τ, 0 ≤ τ → β t τ = Φ t * w τ)
    (hpast : ∀ t, IntegrableOn (fun τ => I (t - τ) * w τ) (Ici (0 : ℝ)))
    (hforward : ∀ t, IntegrableOn (fun τ => β (t + τ) τ) (Ici (0 : ℝ)))
    (hrenewal : ∀ t, I t = ∫ τ in Ici (0 : ℝ), β t τ * I (t - τ))
    (r : ℝ) (hI0 : 0 < I 0)
    (hexponential : ∀ t, I t = I 0 * Real.exp (r * t))
    (hmoment : IntegrableOn (fun τ => Real.exp (-r * τ) * w τ) (Ici (0 : ℝ)))
    (s t : ℝ) :
    instantaneousReproduction β s = instantaneousReproduction β t := by
  obtain ⟨-, -, -, hexp⟩ := caseReproduction_eq_forwardAverage.1 I Φ w β
    hI hβ hw hw_integrable hw_mass hseparable hpast hforward hrenewal
  obtain ⟨hRs, hRcs, -⟩ := hexp r hI0 hexponential hmoment s
  obtain ⟨hRt, hRct, -⟩ := hexp r hI0 hexponential hmoment t
  rw [hRs, hRt, hRcs, hRct]

theorem continuous_renewal_factored (I Φ w : ℝ → ℝ) (β : ℝ → ℝ → ℝ)
    (hI : ∀ t, 0 ≤ I t)
    (hβ : ∀ t τ, 0 ≤ τ → 0 ≤ β t τ)
    (hw : ∀ τ, 0 ≤ τ → 0 ≤ w τ)
    (hw_integrable : IntegrableOn w (Ici (0 : ℝ)))
    (hw_mass : ∫ τ in Ici (0 : ℝ), w τ = 1)
    (hseparable : ∀ t τ, 0 ≤ τ → β t τ = Φ t * w τ)
    (hpast : ∀ t, IntegrableOn (fun τ => I (t - τ) * w τ) (Ici (0 : ℝ)))
    (hforward : ∀ t, IntegrableOn (fun τ => β (t + τ) τ) (Ici (0 : ℝ)))
    (hrenewal : ∀ t, I t = ∫ τ in Ici (0 : ℝ), β t τ * I (t - τ))
    (t : ℝ) :
    I t = ∫ τ in Ici (0 : ℝ), instantaneousReproduction β t * w τ * I (t - τ) := by
  obtain ⟨hβR, -, -, -⟩ := caseReproduction_eq_forwardAverage.1 I Φ w β
    hI hβ hw hw_integrable hw_mass hseparable hpast hforward hrenewal
  have hmem : ∀ᵐ τ ∂(volume.restrict (Ici (0 : ℝ))), τ ∈ Ici (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ici
  rw [hrenewal t]
  refine integral_congr_ae ?_
  filter_upwards [hmem] with τ hτ
  rw [hβR t τ (mem_Ici.mp hτ)]

/-- Concrete continuous instance: exponential generation-time density on `[0, ∞)`. -/
private noncomputable def wExp : ℝ → ℝ := fun τ => if 0 ≤ τ then Real.exp (-τ) else 0

/-- Concrete continuous instance: exponential incidence at growth rate `r`. -/
private noncomputable def incExp (r : ℝ) : ℝ → ℝ := fun t => Real.exp (r * t)

/-- Concrete continuous instance: constant instantaneous factor `1 + r`. -/
private def phiExp (r : ℝ) : ℝ → ℝ := fun _ => 1 + r

/-- Concrete continuous instance: separable infectiousness `β t τ = Φ t * w τ`. -/
private noncomputable def betaExp (r : ℝ) : ℝ → ℝ → ℝ := fun t τ => phiExp r t * wExp τ

private lemma wExp_of_nonneg {τ : ℝ} (h : 0 ≤ τ) : wExp τ = Real.exp (-τ) := by
  simp [wExp, h]

private lemma exp_combine (r τ : ℝ) :
    Real.exp (-r * τ) * Real.exp (-τ) = Real.exp ((-(1 + r)) * τ) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma integral_exp_core (r : ℝ) (hr : -1 < r) :
    (∫ τ in Ici (0 : ℝ), Real.exp ((-(1 + r)) * τ)) = (1 + r)⁻¹ := by
  have ha : -(1 + r) < 0 := by linarith
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero]
  rw [neg_div_neg_eq, one_div]

private lemma hwExp_integrable : IntegrableOn wExp (Ici (0 : ℝ)) := by
  have hbase : IntegrableOn (fun τ : ℝ => Real.exp (-τ)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_Ioi 0
  have hpt : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (-τ) = wExp τ := by
    intro τ hτ
    exact (wExp_of_nonneg (mem_Ioi.mp hτ).le).symm
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact hbase.congr_fun hpt measurableSet_Ioi

private lemma hwExp_mass : (∫ τ in Ici (0 : ℝ), wExp τ) = 1 := by
  have hcongr : (∫ τ in Ici (0 : ℝ), wExp τ) = ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) := by
    rw [integral_Ici_eq_integral_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact wExp_of_nonneg (mem_Ioi.mp hτ).le
  rw [hcongr, integral_exp_neg_Ioi_zero]

private lemma momentExp_val (r : ℝ) (hr : -1 < r) :
    (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * wExp τ) = (1 + r)⁻¹ := by
  have hcongr : (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * wExp τ)
      = ∫ τ in Ici (0 : ℝ), Real.exp ((-(1 + r)) * τ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
    rw [wExp_of_nonneg (mem_Ici.mp hτ)]
    exact exp_combine r τ
  rw [hcongr]
  exact integral_exp_core r hr

private lemma hmomentExp (r : ℝ) (hr : -1 < r) :
    IntegrableOn (fun τ => Real.exp (-r * τ) * wExp τ) (Ici (0 : ℝ)) := by
  have ha : -(1 + r) < 0 := by linarith
  have hbase : IntegrableOn (fun τ : ℝ => Real.exp ((-(1 + r)) * τ)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi ha 0
  have hpt : ∀ τ ∈ Ioi (0 : ℝ),
      Real.exp ((-(1 + r)) * τ) = Real.exp (-r * τ) * wExp τ := by
    intro τ hτ
    have h0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
    rw [wExp_of_nonneg h0]
    exact (exp_combine r τ).symm
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact hbase.congr_fun hpt measurableSet_Ioi

private lemma hpastExp (r : ℝ) (hr : -1 < r) (t : ℝ) :
    IntegrableOn (fun τ => incExp r (t - τ) * wExp τ) (Ici (0 : ℝ)) := by
  have ha : -(1 + r) < 0 := by linarith
  have hbase : IntegrableOn
      (fun τ : ℝ => Real.exp (r * t) * Real.exp ((-(1 + r)) * τ)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  have hpt : ∀ τ ∈ Ioi (0 : ℝ),
      Real.exp (r * t) * Real.exp ((-(1 + r)) * τ)
        = incExp r (t - τ) * wExp τ := by
    intro τ hτ
    have h0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
    have e1 : Real.exp (r * (t - τ)) = Real.exp (r * t) * Real.exp (-r * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hinc : incExp r (t - τ) = Real.exp (r * (t - τ)) := rfl
    rw [hinc, wExp_of_nonneg h0, e1, mul_assoc, exp_combine]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact hbase.congr_fun hpt measurableSet_Ioi

private lemma hforwardExp (r : ℝ) (t : ℝ) :
    IntegrableOn (fun τ => betaExp r (t + τ) τ) (Ici (0 : ℝ)) := by
  have hpt : ∀ τ ∈ Ici (0 : ℝ), (1 + r) * wExp τ = betaExp r (t + τ) τ :=
    fun τ _ => rfl
  have hcm : IntegrableOn (fun τ => (1 + r) * wExp τ) (Ici (0 : ℝ)) :=
    hwExp_integrable.const_mul (1 + r)
  exact hcm.congr_fun hpt measurableSet_Ici

private lemma hrenewalExp (r : ℝ) (hr : -1 < r) (t : ℝ) :
    incExp r t = ∫ τ in Ici (0 : ℝ), betaExp r t τ * incExp r (t - τ) := by
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have hne : (1 : ℝ) + r ≠ 0 := h1r.ne'
  have hcongr : (∫ τ in Ici (0 : ℝ), betaExp r t τ * incExp r (t - τ))
      = ((1 + r) * Real.exp (r * t))
        * (∫ τ in Ici (0 : ℝ), Real.exp ((-(1 + r)) * τ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
    have h0 : 0 ≤ τ := mem_Ici.mp hτ
    have e1 : Real.exp (r * (t - τ)) = Real.exp (r * t) * Real.exp (-r * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-τ) * Real.exp (-r * τ) = Real.exp ((-(1 + r)) * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hinc1 : incExp r (t - τ) = Real.exp (r * (t - τ)) := rfl
    have hbeta : betaExp r t τ = (1 + r) * wExp τ := rfl
    rw [hbeta, hinc1, wExp_of_nonneg h0, e1]
    calc ((1 + r) * Real.exp (-τ)) * (Real.exp (r * t) * Real.exp (-r * τ))
        = ((1 + r) * Real.exp (r * t)) * (Real.exp (-τ) * Real.exp (-r * τ)) := by
          ring
      _ = ((1 + r) * Real.exp (r * t)) * Real.exp ((-(1 + r)) * τ) := by rw [h2]
  rw [hcongr, integral_exp_core r hr]
  have hinc : incExp r t = Real.exp (r * t) := rfl
  rw [hinc]
  calc Real.exp (r * t)
      = Real.exp (r * t) * ((1 + r) * (1 + r)⁻¹) := by
        rw [mul_inv_cancel₀ hne, mul_one]
    _ = ((1 + r) * Real.exp (r * t)) * (1 + r)⁻¹ := by ring

private lemma hIExp (r : ℝ) : ∀ t, 0 ≤ incExp r t :=
  fun _ => (Real.exp_pos _).le

private lemma hβExp (r : ℝ) (hr : -1 < r) : ∀ t τ, 0 ≤ τ → 0 ≤ betaExp r t τ := by
  intro t τ hτ
  have h1r : (0 : ℝ) ≤ 1 + r := by linarith
  have hw : 0 ≤ wExp τ := by
    rw [wExp_of_nonneg hτ]
    exact (Real.exp_pos _).le
  have hbeta : betaExp r t τ = (1 + r) * wExp τ := rfl
  rw [hbeta]
  exact mul_nonneg h1r hw

private lemma hwExp_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ wExp τ := by
  intro τ hτ
  rw [wExp_of_nonneg hτ]
  exact (Real.exp_pos _).le

private lemma hsepExp (r : ℝ) :
    ∀ t τ, 0 ≤ τ → betaExp r t τ = phiExp r t * wExp τ :=
  fun _ _ _ => rfl

private lemma hI0Exp (r : ℝ) : 0 < incExp r 0 := by
  have h : incExp r 0 = 1 := by
    have h0 : incExp r 0 = Real.exp (r * 0) := rfl
    rw [h0, mul_zero, Real.exp_zero]
  rw [h]
  norm_num

private lemma hexponentialExp (r : ℝ) :
    ∀ t, incExp r t = incExp r 0 * Real.exp (r * t) := by
  intro t
  have h0 : incExp r 0 = 1 := by
    have h0' : incExp r 0 = Real.exp (r * 0) := rfl
    rw [h0', mul_zero, Real.exp_zero]
  have ht : incExp r t = Real.exp (r * t) := rfl
  rw [h0, ht, one_mul]

theorem continuous_exp_case_eq (r : ℝ) (hr : -1 < r) (t : ℝ) :
    caseReproduction (betaExp r) t = 1 + r := by
  obtain ⟨-, -, -, hexp⟩ := caseReproduction_eq_forwardAverage.1 (incExp r) (phiExp r)
    wExp (betaExp r) (hIExp r) (hβExp r hr) hwExp_nonneg hwExp_integrable hwExp_mass
    (hsepExp r) (hpastExp r hr) (hforwardExp r) (hrenewalExp r hr)
  obtain ⟨-, hRc, -⟩ := hexp r (hI0Exp r) (hexponentialExp r) (hmomentExp r hr) t
  rw [hRc, momentExp_val r hr, one_div, inv_inv]

theorem continuous_exp_instantaneous_eq (r : ℝ) (hr : -1 < r) (t : ℝ) :
    instantaneousReproduction (betaExp r) t = 1 + r := by
  obtain ⟨-, -, -, hexp⟩ := caseReproduction_eq_forwardAverage.1 (incExp r) (phiExp r)
    wExp (betaExp r) (hIExp r) (hβExp r hr) hwExp_nonneg hwExp_integrable hwExp_mass
    (hsepExp r) (hpastExp r hr) (hforwardExp r) (hrenewalExp r hr)
  obtain ⟨hR, -, -⟩ := hexp r (hI0Exp r) (hexponentialExp r) (hmomentExp r hr) t
  rw [hR]
  exact continuous_exp_case_eq r hr t

theorem continuous_exp_reproductionNumber_eq (r : ℝ) (hr : -1 < r) :
    MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
      (generationIntervalMeasure wExp) r = 1 + r := by
  obtain ⟨-, -, -, hexp⟩ := caseReproduction_eq_forwardAverage.1 (incExp r) (phiExp r)
    wExp (betaExp r) (hIExp r) (hβExp r hr) hwExp_nonneg hwExp_integrable hwExp_mass
    (hsepExp r) (hpastExp r hr) (hforwardExp r) (hrenewalExp r hr)
  obtain ⟨-, -, hRN⟩ := hexp r (hI0Exp r) (hexponentialExp r) (hmomentExp r hr) 0
  rw [continuous_exp_case_eq r hr 0] at hRN
  exact hRN.symm

theorem continuous_exp_reproductionNumber_expMeasure (r : ℝ) (hr : -1 < r) :
    MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
      (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹) r = 1 + r := by
  have h := MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_expMeasure
    (T := 1) (r := r) one_pos (by simpa using hr)
  simpa using h

private lemma genMeasure_wExp_eq :
    generationIntervalMeasure wExp = ProbabilityTheory.expMeasure (1 : ℝ)⁻¹ := by
  rw [inv_one]
  unfold generationIntervalMeasure ProbabilityTheory.expMeasure
    ProbabilityTheory.gammaMeasure
  rw [← withDensity_indicator measurableSet_Ici]
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (mem_Ici.mpr hx), wExp_of_nonneg hx]
    have hpdf : ProbabilityTheory.gammaPDFReal 1 1 x = Real.exp (-x) := by
      simp only [ProbabilityTheory.gammaPDFReal, hx, ite_true, Real.one_rpow,
        Real.Gamma_one, sub_self, Real.rpow_zero, one_mul]
      norm_num
    unfold ProbabilityTheory.gammaPDF
    rw [hpdf]
  · rw [Set.indicator_of_notMem (fun h => hx (mem_Ici.mp h))]
    simp only [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, hx, ite_false]
    exact ENNReal.ofReal_zero.symm

theorem continuous_exp_reproductionNumber_via_expMeasure (r : ℝ) (hr : -1 < r) :
    MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
      (generationIntervalMeasure wExp) r = 1 + r := by
  rw [genMeasure_wExp_eq]
  exact continuous_exp_reproductionNumber_expMeasure r hr

private def wOne : ℕ → ℝ := fun j => if j = 1 then 1 else 0

private def phiThree : ℤ → ℝ := fun _ => 3

private def betaThree : ℤ → ℕ → ℝ := fun t j => phiThree t * wOne j

private noncomputable def incThree : ℤ → ℝ := fun t => (3 : ℝ) ^ t

private lemma wOne_one : wOne 1 = 1 := by
  simp [wOne]

private lemma wOne_ne_one (j : ℕ) (hj : j ≠ 1) : wOne j = 0 := by
  simp [wOne, hj]

private lemma incThree_pos (t : ℤ) : 0 < incThree t :=
  zpow_pos ((by norm_num : (0 : ℝ) < 3)) t

private lemma incThree_succ (t : ℤ) : incThree t = 3 * incThree (t - 1) := by
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have h := zpow_add_one₀ h3 (t - 1)
  rw [sub_add_cancel] at h
  unfold incThree
  rw [h]
  ring

private lemma hI0 : ∀ t, 0 ≤ incThree t := fun t => (incThree_pos t).le

private lemma hw0 : ∀ j, 1 ≤ j → 0 ≤ wOne j := by
  intro j _
  by_cases hj : j = 1
  · rw [hj, wOne_one]
    norm_num
  · simp [wOne_ne_one j hj]

private lemma hβ0 : ∀ t j, 1 ≤ j → 0 ≤ betaThree t j := by
  intro t j _
  simp only [betaThree, phiThree]
  by_cases hj : j = 1
  · rw [hj, wOne_one]
    norm_num
  · simp [wOne_ne_one j hj]

private lemma hw0_single (j : ℕ) (hj : j ≠ 0) : wOne (j + 1) = 0 :=
  wOne_ne_one (j + 1) (by omega)

private lemma hw0_sum : Summable (fun j : ℕ => wOne (j + 1)) :=
  (hasSum_single (f := fun j : ℕ => wOne (j + 1)) 0
    (fun j hj => hw0_single j hj)).summable

private lemma hw0_mass : (∑' j : ℕ, wOne (j + 1)) = 1 := by
  have h : (∑' j : ℕ, wOne (j + 1)) = (fun j : ℕ => wOne (j + 1)) 0 :=
    tsum_eq_single 0 (fun j hj => hw0_single j hj)
  have h0 : (fun j : ℕ => wOne (j + 1)) 0 = 1 := by
    simp [wOne_one]
  rw [h, h0]

private lemma hsep0 : ∀ t j, 1 ≤ j → betaThree t j = phiThree t * wOne j :=
  fun _ _ _ => rfl

private lemma hpast0_single (t : ℤ) (j : ℕ) (hj : j ≠ 0) :
    incThree (t - (j + 1 : ℕ)) * wOne (j + 1) = 0 := by
  have hw0 : wOne (j + 1) = 0 := wOne_ne_one (j + 1) (by omega)
  simp [hw0]

private lemma hpast0 (t : ℤ) :
    Summable (fun j : ℕ => incThree (t - (j + 1 : ℕ)) * wOne (j + 1)) :=
  (hasSum_single (f := fun j : ℕ => incThree (t - (j + 1 : ℕ)) * wOne (j + 1)) 0
    (fun j hj => hpast0_single t j hj)).summable

private lemma hT0_val (t : ℤ) :
    binnedTotalInfectivity incThree wOne t = incThree (t - 1) := by
  have h : (∑' j : ℕ, incThree (t - (j + 1 : ℕ)) * wOne (j + 1)) =
      (fun j : ℕ => incThree (t - (j + 1 : ℕ)) * wOne (j + 1)) 0 :=
    tsum_eq_single 0 (fun j hj => hpast0_single t j hj)
  have h0 : (fun j : ℕ => incThree (t - (j + 1 : ℕ)) * wOne (j + 1)) 0 =
      incThree (t - 1) := by
    simp [wOne_one]
  unfold binnedTotalInfectivity
  rw [h, h0]

private lemma hfwd0_single (t : ℤ) (j : ℕ) (hj : j ≠ 0) :
    betaThree (t + (j + 1 : ℕ)) (j + 1) = 0 := by
  have hw0 : wOne (j + 1) = 0 := wOne_ne_one (j + 1) (by omega)
  simp [betaThree, phiThree, hw0]

private lemma hfwd0 (t : ℤ) :
    Summable (fun j : ℕ => betaThree (t + (j + 1 : ℕ)) (j + 1)) :=
  (hasSum_single (f := fun j : ℕ => betaThree (t + (j + 1 : ℕ)) (j + 1)) 0
    (fun j hj => hfwd0_single t j hj)).summable

private lemma hren0 (t : ℤ) :
    incThree t = ∑' j : ℕ, betaThree t (j + 1) * incThree (t - (j + 1 : ℕ)) := by
  have h : (∑' j : ℕ, betaThree t (j + 1) * incThree (t - (j + 1 : ℕ))) =
      (fun j : ℕ => betaThree t (j + 1) * incThree (t - (j + 1 : ℕ))) 0 :=
    tsum_eq_single 0 (fun j hj => by
      have hw0 : wOne (j + 1) = 0 := wOne_ne_one (j + 1) (by omega)
      simp [betaThree, phiThree, hw0])
  rw [h]
  simp [betaThree, phiThree, wOne_one, incThree_succ t]

private lemma hT0_pos (t : ℤ) : 0 < binnedTotalInfectivity incThree wOne t := by
  rw [hT0_val t]
  exact incThree_pos _

theorem binned_instantaneous_eq_three (t : ℤ) :
    binnedInstantaneousReproduction betaThree t = 3 := by
  obtain ⟨hquot, -, -⟩ := caseReproduction_eq_forwardAverage.2 incThree phiThree wOne
    betaThree hI0 hβ0 hw0 hw0_sum hw0_mass hsep0 hpast0 hfwd0 hren0
  have hR := hquot t (hT0_pos t)
  rw [hT0_val t, incThree_succ t] at hR
  have hne : incThree (t - 1) ≠ 0 := (incThree_pos _).ne'
  rw [mul_div_cancel_right₀ _ hne] at hR
  exact hR

theorem binned_case_forwardSum_eq_three (t : ℤ) :
    binnedCaseReproduction betaThree t = 3 := by
  obtain ⟨-, havg, -⟩ := caseReproduction_eq_forwardAverage.2 incThree phiThree wOne
    betaThree hI0 hβ0 hw0 hw0_sum hw0_mass hsep0 hpast0 hfwd0 hren0
  rw [havg t]
  have h : (∑' j : ℕ, wOne (j + 1) *
      binnedInstantaneousReproduction betaThree (t + (j + 1 : ℕ))) =
      (fun j : ℕ => wOne (j + 1) *
        binnedInstantaneousReproduction betaThree (t + (j + 1 : ℕ))) 0 :=
    tsum_eq_single 0 (fun j hj => by
      have hw0 : wOne (j + 1) = 0 := wOne_ne_one (j + 1) (by omega)
      simp [hw0])
  rw [h]
  have h0 : (fun j : ℕ => wOne (j + 1) *
      binnedInstantaneousReproduction betaThree (t + (j + 1 : ℕ))) 0 =
      binnedInstantaneousReproduction betaThree (t + 1) := by
    simp [wOne_one]
  rw [h0]
  exact binned_instantaneous_eq_three _

theorem binned_case_quotientSum_eq_three (t : ℤ) :
    binnedCaseReproduction betaThree t = 3 := by
  obtain ⟨-, -, hsum⟩ := caseReproduction_eq_forwardAverage.2 incThree phiThree wOne
    betaThree hI0 hβ0 hw0 hw0_sum hw0_mass hsep0 hpast0 hfwd0 hren0
  have hpos : ∀ j : ℕ, 0 < binnedTotalInfectivity incThree wOne (t + (j + 1 : ℕ)) := by
    intro j
    exact hT0_pos _
  rw [hsum t hpos]
  have h : (∑' j : ℕ, wOne (j + 1) * incThree (t + (j + 1 : ℕ)) /
      binnedTotalInfectivity incThree wOne (t + (j + 1 : ℕ))) =
      (fun j : ℕ => wOne (j + 1) * incThree (t + (j + 1 : ℕ)) /
        binnedTotalInfectivity incThree wOne (t + (j + 1 : ℕ))) 0 :=
    tsum_eq_single 0 (fun j hj => by
      have hw0 : wOne (j + 1) = 0 := wOne_ne_one (j + 1) (by omega)
      simp [hw0])
  rw [h]
  have e1 : (fun j : ℕ => wOne (j + 1) * incThree (t + (j + 1 : ℕ)) /
      binnedTotalInfectivity incThree wOne (t + (j + 1 : ℕ))) 0 =
      incThree (t + 1) / binnedTotalInfectivity incThree wOne (t + 1) := by
    simp [wOne_one]
  have e2 : binnedTotalInfectivity incThree wOne (t + 1) = incThree t := by
    have heq : t + 1 - 1 = t := by omega
    rw [hT0_val, heq]
  have e3 : incThree (t + 1) = 3 * incThree t := by
    have hh := incThree_succ (t + 1)
    rwa [(by omega : t + 1 - 1 = t)] at hh
  rw [e1, e2, e3]
  exact mul_div_cancel_right₀ _ (incThree_pos _).ne'

/-- Two-lag generation mass: `w 1 = w 2 = 1 / 2`, zero elsewhere. -/
private noncomputable def wTwo : ℕ → ℝ :=
  fun j => if j = 1 then 1 / 2 else if j = 2 then 1 / 2 else 0

/-- Constant infectiousness factor `8 / 3` for the two-lag instance. -/
private noncomputable def phiTwo : ℤ → ℝ := fun _ => 8 / 3

/-- Separable binned infectiousness for the two-lag instance. -/
private noncomputable def betaTwo : ℤ → ℕ → ℝ := fun t j => phiTwo t * wTwo j

/-- Doubling binned incidence for the two-lag instance. -/
private noncomputable def incTwo : ℤ → ℝ := fun t => (2 : ℝ) ^ t

private lemma wTwo_one : wTwo 1 = 1 / 2 := by
  simp [wTwo]

private lemma wTwo_two : wTwo 2 = 1 / 2 := by
  simp [wTwo]

private lemma wTwo_ne (j : ℕ) (h1 : j ≠ 1) (h2 : j ≠ 2) : wTwo j = 0 := by
  simp [wTwo, h1, h2]

/-- A sum over `ℕ` supported on `{0, 1}` equals the sum of its two values. -/
private lemma hasSum_two {f : ℕ → ℝ} {a b : ℝ} (h0 : f 0 = a) (h1 : f 1 = b)
    (h : ∀ j, j ≠ 0 → j ≠ 1 → f j = 0) : HasSum f (a + b) := by
  have hg : HasSum (fun j : ℕ => if j = 0 then f j else 0) (f 0) :=
    hasSum_single 0 (fun j hj => by simp [hj])
  have hh : HasSum (fun j : ℕ => if j = 1 then f j else 0) (f 1) :=
    hasSum_single 1 (fun j hj => by simp [hj])
  have hadd := hg.add hh
  rw [h0, h1] at hadd
  refine hadd.congr_fun (fun j => ?_)
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · by_cases hj1 : j = 1
    · subst hj1
      simp
    · simp [hj0, hj1, h j hj0 hj1]

private lemma summable_two {f : ℕ → ℝ} (h : ∀ j, j ≠ 0 → j ≠ 1 → f j = 0) :
    Summable f :=
  (hasSum_two rfl rfl h).summable

private lemma tsum_two {f : ℕ → ℝ} (h : ∀ j, j ≠ 0 → j ≠ 1 → f j = 0) :
    ∑' j, f j = f 0 + f 1 :=
  (hasSum_two rfl rfl h).tsum_eq

private lemma incTwo_pos (t : ℤ) : 0 < incTwo t :=
  zpow_pos ((by norm_num : (0 : ℝ) < 2)) t

private lemma incTwo_succ (t : ℤ) : incTwo t = 2 * incTwo (t - 1) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h := zpow_add_one₀ h2 (t - 1)
  rw [sub_add_cancel] at h
  unfold incTwo
  rw [h]
  ring

private lemma hI2 : ∀ t, 0 ≤ incTwo t := fun t => (incTwo_pos t).le

private lemma hw2 : ∀ j, 1 ≤ j → 0 ≤ wTwo j := by
  intro j _
  by_cases h1 : j = 1
  · rw [h1, wTwo_one]
    norm_num
  · by_cases h2 : j = 2
    · rw [h2, wTwo_two]
      norm_num
    · simp [wTwo_ne j h1 h2]

private lemma hβ2 : ∀ t j, 1 ≤ j → 0 ≤ betaTwo t j := by
  intro t j _
  simp only [betaTwo, phiTwo]
  by_cases h1 : j = 1
  · rw [h1, wTwo_one]
    norm_num
  · by_cases h2 : j = 2
    · rw [h2, wTwo_two]
      norm_num
    · simp [wTwo_ne j h1 h2]

private lemma hsep2 : ∀ t j, 1 ≤ j → betaTwo t j = phiTwo t * wTwo j :=
  fun _ _ _ => rfl

private lemma hw2_supp (j : ℕ) (hj0 : j ≠ 0) (hj1 : j ≠ 1) : wTwo (j + 1) = 0 :=
  wTwo_ne (j + 1) (by omega) (by omega)

private lemma hw2_sum : Summable (fun j : ℕ => wTwo (j + 1)) :=
  summable_two hw2_supp

private lemma hw2_mass : (∑' j : ℕ, wTwo (j + 1)) = 1 := by
  rw [tsum_two hw2_supp]
  have m0 : wTwo (0 + 1) = 1 / 2 := by simp [wTwo_one]
  have m1 : wTwo (1 + 1) = 1 / 2 := by simp [wTwo_two]
  rw [m0, m1]
  norm_num

private lemma hpast2_supp (t : ℤ) (j : ℕ) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    incTwo (t - (j + 1 : ℕ)) * wTwo (j + 1) = 0 := by
  have hw : wTwo (j + 1) = 0 := wTwo_ne (j + 1) (by omega) (by omega)
  simp [hw]

private lemma hpast2 (t : ℤ) :
    Summable (fun j : ℕ => incTwo (t - (j + 1 : ℕ)) * wTwo (j + 1)) :=
  summable_two (hpast2_supp t)

private lemma hT2_val (t : ℤ) :
    binnedTotalInfectivity incTwo wTwo t
      = (1 / 2) * incTwo (t - 1) + (1 / 2) * incTwo (t - 2) := by
  have p0 : incTwo (t - (0 + 1 : ℕ)) * wTwo (0 + 1)
      = incTwo (t - 1) * (1 / 2) := by simp [wTwo_one]
  have p1 : incTwo (t - (1 + 1 : ℕ)) * wTwo (1 + 1)
      = incTwo (t - 2) * (1 / 2) := by simp [wTwo_two]
  unfold binnedTotalInfectivity
  rw [tsum_two (hpast2_supp t), p0, p1]
  ring

private lemma hT2_pos (t : ℤ) : 0 < binnedTotalInfectivity incTwo wTwo t := by
  rw [hT2_val t]
  exact add_pos (mul_pos (by norm_num) (incTwo_pos _))
    (mul_pos (by norm_num) (incTwo_pos _))

private lemma hfwd2_supp (t : ℤ) (j : ℕ) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    betaTwo (t + (j + 1 : ℕ)) (j + 1) = 0 := by
  have hw : wTwo (j + 1) = 0 := wTwo_ne (j + 1) (by omega) (by omega)
  simp [betaTwo, phiTwo, hw]

private lemma hfwd2 (t : ℤ) :
    Summable (fun j : ℕ => betaTwo (t + (j + 1 : ℕ)) (j + 1)) :=
  summable_two (hfwd2_supp t)

private lemma hren2_sum (t : ℤ) :
    (∑' j : ℕ, betaTwo t (j + 1) * incTwo (t - (j + 1 : ℕ)))
      = (8 / 3) * (1 / 2) * incTwo (t - 1) + (8 / 3) * (1 / 2) * incTwo (t - 2) := by
  have hsupp : ∀ j, j ≠ 0 → j ≠ 1 →
      betaTwo t (j + 1) * incTwo (t - (j + 1 : ℕ)) = 0 := by
    intro j hj0 hj1
    have hw : wTwo (j + 1) = 0 := wTwo_ne (j + 1) (by omega) (by omega)
    simp [betaTwo, phiTwo, hw]
  rw [tsum_two hsupp]
  have r0 : betaTwo t (0 + 1) * incTwo (t - (0 + 1 : ℕ))
      = (8 / 3) * (1 / 2) * incTwo (t - 1) := by
    simp [betaTwo, phiTwo, wTwo_one]
  have r1 : betaTwo t (1 + 1) * incTwo (t - (1 + 1 : ℕ))
      = (8 / 3) * (1 / 2) * incTwo (t - 2) := by
    simp [betaTwo, phiTwo, wTwo_two]
  rw [r0, r1]

private lemma hren2 (t : ℤ) :
    incTwo t = ∑' j : ℕ, betaTwo t (j + 1) * incTwo (t - (j + 1 : ℕ)) := by
  rw [hren2_sum t]
  have e1 := incTwo_succ t
  have e2 := incTwo_succ (t - 1)
  rw [show t - 1 - 1 = t - 2 by ring] at e2
  linear_combination e1 + (2 / 3) * e2

private lemma hIT (s : ℤ) :
    incTwo s = (8 / 3) * binnedTotalInfectivity incTwo wTwo s := by
  rw [hren2 s, hren2_sum s, hT2_val s]
  ring

theorem binnedTwo_instantaneous_eq (t : ℤ) :
    binnedInstantaneousReproduction betaTwo t = 8 / 3 := by
  obtain ⟨hquot, -, -⟩ := caseReproduction_eq_forwardAverage.2 incTwo phiTwo wTwo
    betaTwo hI2 hβ2 hw2 hw2_sum hw2_mass hsep2 hpast2 hfwd2 hren2
  have hR := hquot t (hT2_pos t)
  rw [hIT t] at hR
  have hne : binnedTotalInfectivity incTwo wTwo t ≠ 0 := (hT2_pos t).ne'
  rw [mul_div_cancel_right₀ _ hne] at hR
  exact hR

theorem binnedTwo_forwardSum_eq (t : ℤ) :
    binnedCaseReproduction betaTwo t = 8 / 3 := by
  obtain ⟨-, havg, -⟩ := caseReproduction_eq_forwardAverage.2 incTwo phiTwo wTwo
    betaTwo hI2 hβ2 hw2 hw2_sum hw2_mass hsep2 hpast2 hfwd2 hren2
  rw [havg t]
  have hsupp : ∀ j, j ≠ 0 → j ≠ 1 →
      wTwo (j + 1) * binnedInstantaneousReproduction betaTwo (t + (j + 1 : ℕ)) = 0 := by
    intro j hj0 hj1
    have hw : wTwo (j + 1) = 0 := wTwo_ne (j + 1) (by omega) (by omega)
    simp [hw]
  rw [tsum_two hsupp]
  have s0 : wTwo (0 + 1) *
      binnedInstantaneousReproduction betaTwo (t + (0 + 1 : ℕ))
      = (1 / 2) * (8 / 3) := by
    have e0 : binnedInstantaneousReproduction betaTwo (t + 1) = 8 / 3 :=
      binnedTwo_instantaneous_eq _
    simp [wTwo_one, e0]
  have s1 : wTwo (1 + 1) *
      binnedInstantaneousReproduction betaTwo (t + (1 + 1 : ℕ))
      = (1 / 2) * (8 / 3) := by
    have e1 : binnedInstantaneousReproduction betaTwo (t + 2) = 8 / 3 :=
      binnedTwo_instantaneous_eq _
    simp [wTwo_two, e1]
  rw [s0, s1]
  norm_num

theorem binnedTwo_quotientSum_eq (t : ℤ) :
    binnedCaseReproduction betaTwo t = 8 / 3 := by
  obtain ⟨-, -, hsum⟩ := caseReproduction_eq_forwardAverage.2 incTwo phiTwo wTwo
    betaTwo hI2 hβ2 hw2 hw2_sum hw2_mass hsep2 hpast2 hfwd2 hren2
  have hpos : ∀ j : ℕ, 0 < binnedTotalInfectivity incTwo wTwo (t + (j + 1 : ℕ)) := by
    intro j
    exact hT2_pos _
  rw [hsum t hpos]
  have hsupp : ∀ j, j ≠ 0 → j ≠ 1 →
      wTwo (j + 1) * incTwo (t + (j + 1 : ℕ)) /
        binnedTotalInfectivity incTwo wTwo (t + (j + 1 : ℕ)) = 0 := by
    intro j hj0 hj1
    have hw : wTwo (j + 1) = 0 := wTwo_ne (j + 1) (by omega) (by omega)
    simp [hw]
  rw [tsum_two hsupp]
  have q0 : wTwo (0 + 1) * incTwo (t + (0 + 1 : ℕ)) /
      binnedTotalInfectivity incTwo wTwo (t + (0 + 1 : ℕ)) = (1 / 2) * (8 / 3) := by
    have hIT1 : incTwo (t + 1)
        = (8 / 3) * binnedTotalInfectivity incTwo wTwo (t + 1) := hIT (t + 1)
    have hne1 : binnedTotalInfectivity incTwo wTwo (t + 1) ≠ 0 := (hT2_pos _).ne'
    have hred : wTwo (0 + 1) * incTwo (t + (0 + 1 : ℕ)) /
        binnedTotalInfectivity incTwo wTwo (t + (0 + 1 : ℕ))
        = (1 / 2) * incTwo (t + 1) / binnedTotalInfectivity incTwo wTwo (t + 1) := by
      simp [wTwo_one]
    rw [hred, hIT1, mul_div_assoc, mul_div_cancel_right₀ _ hne1]
  have q1 : wTwo (1 + 1) * incTwo (t + (1 + 1 : ℕ)) /
      binnedTotalInfectivity incTwo wTwo (t + (1 + 1 : ℕ)) = (1 / 2) * (8 / 3) := by
    have hIT2 : incTwo (t + 2)
        = (8 / 3) * binnedTotalInfectivity incTwo wTwo (t + 2) := hIT (t + 2)
    have hne2 : binnedTotalInfectivity incTwo wTwo (t + 2) ≠ 0 := (hT2_pos _).ne'
    have hred : wTwo (1 + 1) * incTwo (t + (1 + 1 : ℕ)) /
        binnedTotalInfectivity incTwo wTwo (t + (1 + 1 : ℕ))
        = (1 / 2) * incTwo (t + 2) / binnedTotalInfectivity incTwo wTwo (t + 2) := by
      simp [wTwo_two]
    rw [hred, hIT2, mul_div_assoc, mul_div_cancel_right₀ _ hne2]
  rw [q0, q1]
  norm_num

end DomainsTest.Biology.CaseReproductionNumber
