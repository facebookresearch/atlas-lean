/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Pharmacodynamics
public import Domains.Biology.Biophysics.MetronomicChemotherapy.DoseOptimization
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Cumulative Emax effect of bolus doses in a one-compartment model

Doses `d_i ≥ 0` given as boluses at times `0 ≤ t_1 < ⋯ < t_N` into a compartment with clearance
rate `λ > 0` give the concentration

  `c'(t) = -λ c(t) + ∑ σ d_i δ(t - t_i)`,   `c(0⁻) = 0`,

understood in integrated form, `c(t) = σ ∑_{t_i ≤ t} d_i - λ ∫₀ᵗ c` for almost every
`t ∈ [0, T]`: `c` decays at rate `λ` between doses and jumps by `σ d_i` at `t_i`. The
superposition `bolusConcentration` of the one-compartment bolus washouts is a solution
(`bolusConcentration_eq_sub_integral`), and every integrable solution agrees with it almost
everywhere on `[0, T]` (`ae_eq_bolusConcentration`).

The Emax effect `ρ = k₁ c / (k₂ + c)` (`Pharmacodynamics.response 0 k₁ k₂ 1`) then has the
cumulative effect

  `∫₀ᵀ ρ = (k₁ / λ) log (∏ (∑_{j<i} d_j e^{λ(t_j - t_i)} + d_i + k̃₂) /`
  `∏ (∑_{j≤i} d_j e^{λ(t_j - t_{i+1})} + k̃₂))`,

with `k̃₂ = k₂ / σ` and `t_{N+1} = T` (`integral_response_of_isBolusSolution`); the argument of
the logarithm is `effectLogArgument`. When every `λ (t_{i+1} - t_i)` tends to infinity, it tends
to the fast-clearance objective `∏ (1 + d_i / k̃₂)` (`tendsto_effectLogArgument`).

## References

* L. A. Fernández, C. Pola, J. Sáinz-Pardo, "A mathematical justification for metronomic
  chemotherapy in oncology", Math. Model. Nat. Phenom. 17 (2022), 12; arXiv:2110.07250,
  (5)–(6), Proposition 1, Lemma 1 and (15)–(16).
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open scoped Interval

namespace Domains.Biology.Biophysics.MetronomicChemotherapy

open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount amount_bolus)
open MathlibExt.Biology.Biophysics.Pharmacodynamics (response response_eq response_bounds)

/-- **Bolus concentration in the one-compartment model.** For doses `d i` given at times `t i`,
a clearance rate `lam` and a dose-to-concentration factor `σ`, the value at time `s` of
`∑ i, if t i ≤ s then amount lam 0 (σ * d i) (s - t i) else 0`: the sum, over the doses with
`t i ≤ s`, of the one-compartment amount `amount lam 0 (σ * d i)` (rate `lam`, no infusion,
initial amount `σ * d i`) at the time `s - t i` elapsed since the dose.

Source: Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12;
arXiv:2110.07250, (6) and Proposition 1, formula (12). -/
noncomputable def bolusConcentration {N : ℕ} (lam σ : ℝ) (t d : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ i, if t i ≤ s then amount lam 0 (σ * d i) (s - t i) else 0

/-- **Argument of the logarithm in the cumulative Emax effect of bolus doses.** For a clearance
rate `lam`, a constant `k`, a final time `T`, dose times `t` and doses `d`, the quotient
`(∏ i, (∑ j < i, d j * exp (lam * (t j - t i)) + d i + k)) /`
`∏ i, (∑ j ≤ i, d j * exp (lam * (t j - Fin.snoc t T i.succ)) + k)`, that is
`∏_{i=1}^N (∑_{j<i} d_j e^{λ(t_j - t_i)} + d_i + k) /`
`∏_{i=1}^N (∑_{j≤i} d_j e^{λ(t_j - t_{i+1})} + k)` with `t_{N+1} = T`. The factor `i = 1` of the
numerator is `d_1 + k`, and `x / 0 = 0`.

Source: Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12;
arXiv:2110.07250, Lemma 1, formula (13). -/
noncomputable def effectLogArgument {N : ℕ} (lam k T : ℝ) (t d : Fin N → ℝ) : ℝ :=
  (∏ i, (∑ j < i, d j * exp (lam * (t j - t i)) + d i + k)) /
    ∏ i, (∑ j ≤ i, d j * exp (lam * (t j - Fin.snoc (α := fun _ => ℝ) t T i.succ)) + k)

variable {N : ℕ} {lam σ : ℝ}

/-! ### The concentration -/

-- The dose terms: the washout after dose `i`, started at `t i`.
private lemma bolusConcentration_eq_sum (lam σ : ℝ) (t d : Fin N → ℝ) (s : ℝ) :
    bolusConcentration lam σ t d s =
      σ * ∑ i, d i * (if t i ≤ s then exp (-(lam * (s - t i))) else 0) := by
  rw [bolusConcentration, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [amount_bolus, neg_mul]; ring
  · simp

theorem bolusConcentration_eq (lam σ : ℝ) (t d : Fin N → ℝ) (s : ℝ) :
    bolusConcentration lam σ t d s =
      σ * ∑ i, if t i ≤ s then d i * exp (-(lam * (s - t i))) else 0 := by
  rw [bolusConcentration_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem bolusConcentration_nonneg (hσ : 0 ≤ σ) {t d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    0 ≤ bolusConcentration lam σ t d s := by
  rw [bolusConcentration_eq_sum]
  refine mul_nonneg hσ (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) ?_)
  split_ifs
  · exact (exp_pos _).le
  · exact le_rfl

private lemma measurable_dose (lam τ : ℝ) :
    Measurable fun s : ℝ => if τ ≤ s then exp (-(lam * (s - τ))) else 0 :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem measurable_bolusConcentration (lam σ : ℝ) (t d : Fin N → ℝ) :
    Measurable (bolusConcentration lam σ t d) := by
  rw [show bolusConcentration lam σ t d = fun s =>
      σ * ∑ i, d i * (if t i ≤ s then exp (-(lam * (s - t i))) else 0) from
    funext (bolusConcentration_eq_sum lam σ t d)]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_dose lam (t i)))

private lemma abs_dose_le (hlam : 0 ≤ lam) (τ s : ℝ) :
    |(if τ ≤ s then exp (-(lam * (s - τ))) else 0)| ≤ 1 := by
  split_ifs with h
  · rw [abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hlam (sub_nonneg.2 h)
  · simp

-- A bounded measurable function is interval integrable.
private lemma intervalIntegrable_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [Real.volume_uIoc]
  exact ENNReal.ofReal_ne_top

private lemma intervalIntegrable_dose (hlam : 0 ≤ lam) (τ a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => if τ ≤ s then exp (-(lam * (s - τ))) else 0) volume a b :=
  intervalIntegrable_of_abs_le (measurable_dose lam τ) (abs_dose_le hlam τ) a b

private lemma abs_bolusConcentration_le (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) {t d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (s : ℝ) : |bolusConcentration lam σ t d s| ≤ σ * ∑ i, d i := by
  rw [abs_of_nonneg (bolusConcentration_nonneg hσ hd s), bolusConcentration_eq_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hσ
  calc d i * (if t i ≤ s then exp (-(lam * (s - t i))) else 0) ≤ d i * 1 :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_dose_le hlam _ _)) (hd i)
    _ = d i := mul_one _

theorem intervalIntegrable_bolusConcentration (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) {t d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (a b : ℝ) :
    IntervalIntegrable (bolusConcentration lam σ t d) volume a b :=
  intervalIntegrable_of_abs_le (measurable_bolusConcentration lam σ t d)
    (abs_bolusConcentration_le hlam hσ hd) a b

/-! ### The bolus equation in integrated form -/

-- The integral of one washout: `lam ∫₀ˢ g = [τ ≤ s] - g(s)`.
private lemma mul_integral_dose (hlam : 0 < lam) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    lam * ∫ u in (0)..s, (if τ ≤ u then exp (-(lam * (u - τ))) else 0) =
      (if τ ≤ s then 1 else 0) - (if τ ≤ s then exp (-(lam * (s - τ))) else 0) := by
  by_cases hτs : τ ≤ s
  · simp only [hτs, ite_true]
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_dose hlam.le τ 0 τ)
      (intervalIntegrable_dose hlam.le τ τ s)]
    have h1 : ∫ u in (0)..τ, (if τ ≤ u then exp (-(lam * (u - τ))) else 0) = 0 := by
      have : ∫ u in (0)..τ, (if τ ≤ u then exp (-(lam * (u - τ))) else 0) =
          ∫ _u in (0)..τ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ u : ℝ, u ≠ τ := by rw [ae_iff]; simp
        filter_upwards [hne] with u hu huI
        rw [uIoc_of_le hτ] at huI
        simp [not_le.2 (lt_of_le_of_ne huI.2 hu)]
      rw [this, intervalIntegral.integral_zero]
    have h2 : ∫ u in τ..s, (if τ ≤ u then exp (-(lam * (u - τ))) else 0) =
        ∫ u in τ..s, exp (-(lam * (u - τ))) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hτs] at hu
      simp [hu.1]
    have hderiv : ∀ u ∈ uIcc τ s,
        HasDerivAt (fun u => -exp (-(lam * (u - τ))) / lam) (exp (-(lam * (u - τ)))) u := by
      intro u _
      have h := ((((hasDerivAt_id u).sub_const τ).const_mul lam).neg.exp).neg.div_const lam
      refine h.congr_deriv ?_
      simp only [id, Pi.neg_apply]
      field_simp
    rw [h1, h2, zero_add, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u => exp (-(lam * (u - τ)))).intervalIntegrable τ s)]
    simp only [sub_self, mul_zero, neg_zero, exp_zero]
    field_simp
    ring
  · simp only [hτs, ite_false, sub_zero]
    have : ∫ u in (0)..s, (if τ ≤ u then exp (-(lam * (u - τ))) else 0) =
        ∫ _u in (0)..s, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hs] at hu
      simp [not_le.2 (lt_of_le_of_lt hu.2 (not_le.1 hτs))]
    rw [this, intervalIntegral.integral_zero, mul_zero]

-- The superposition solves the bolus equation in integrated form.
theorem bolusConcentration_eq_sub_integral (hlam : 0 < lam) {t d : Fin N → ℝ}
    (ht : ∀ i, 0 ≤ t i) {s : ℝ} (hs : 0 ≤ s) :
    bolusConcentration lam σ t d s =
      σ * ∑ i, (if t i ≤ s then d i else 0) -
        lam * ∫ u in (0)..s, bolusConcentration lam σ t d u := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun u => d i * (if t i ≤ u then exp (-(lam * (u - t i))) else 0)) volume 0 s :=
    fun i _ => (intervalIntegrable_dose hlam.le (t i) 0 s).const_mul (d i)
  have hc : ∫ u in (0)..s, bolusConcentration lam σ t d u =
      σ * ∑ i, d i * ∫ u in (0)..s, (if t i ≤ u then exp (-(lam * (u - t i))) else 0) := by
    simp_rw [bolusConcentration_eq_sum]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hc, bolusConcentration_eq_sum]
  have hterm : ∀ i, lam * (d i * ∫ u in (0)..s, (if t i ≤ u then exp (-(lam * (u - t i))) else 0)) =
      d i * ((if t i ≤ s then 1 else 0) - (if t i ≤ s then exp (-(lam * (s - t i))) else 0)) :=
    fun i => by rw [← mul_integral_dose hlam (ht i) hs]; ring
  have : lam * (σ * ∑ i, d i * ∫ u in (0)..s, (if t i ≤ u then exp (-(lam * (u - t i))) else 0)) =
      σ * ∑ i, d i * ((if t i ≤ s then 1 else 0) -
        (if t i ≤ s then exp (-(lam * (s - t i))) else 0)) := by
    rw [mul_left_comm, Finset.mul_sum]
    simp_rw [hterm]
  rw [this, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

-- Every integrable solution of the integrated bolus equation is the superposition, almost
-- everywhere on `[0, T]`.
theorem ae_eq_bolusConcentration (hlam : 0 < lam) (hσ : 0 ≤ σ) {T : ℝ} (hT : 0 ≤ T)
    {t d : Fin N → ℝ} (ht : ∀ i, 0 ≤ t i) (hd : ∀ i, 0 ≤ d i) {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 T)
    (hsol : ∀ᵐ s, s ∈ Icc 0 T →
      c s = σ * ∑ i, (if t i ≤ s then d i else 0) - lam * ∫ u in (0)..s, c u) :
    ∀ᵐ s, s ∈ Icc 0 T → c s = bolusConcentration lam σ t d s := by
  set cs := bolusConcentration lam σ t d
  have hcs := intervalIntegrable_bolusConcentration hlam.le hσ hd (t := t) 0 T
  set e : ℝ → ℝ := fun s => c s - cs s with he
  have hei : IntervalIntegrable e volume 0 T := hc.sub hcs
  set E : ℝ → ℝ := fun s => ∫ u in (0)..s, e u with hE
  have hsubI : ∀ s ∈ Icc 0 T, uIcc 0 s ⊆ uIcc 0 T := fun s hs =>
    uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact hs)
  -- `e = -lam E` almost everywhere on `[0, T]`
  have hae : ∀ᵐ s, s ∈ Icc 0 T → e s = -lam * E s := by
    filter_upwards [hsol] with s hs hsI
    have h1 := hs hsI
    have h2 := bolusConcentration_eq_sub_integral (σ := σ) (d := d) hlam ht hsI.1
    simp only [e, E]
    rw [intervalIntegral.integral_sub (hc.mono_set (hsubI s hsI)) (hcs.mono_set (hsubI s hsI))]
    change c s - cs s = _
    rw [h1]
    conv_lhs => rw [show cs s = bolusConcentration lam σ t d s from rfl, h2]
    ring
  have hEc : ContinuousOn E (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' hei (left_mem_uIcc (a := 0) (b := T))
    rwa [uIcc_of_le hT] at this
  -- `E` solves `E' = -lam E` on `(0, T)`
  have hEint : ∀ s ∈ Icc 0 T, E s = ∫ u in (0)..s, -lam * E u := fun s hs => by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with u hu huI
    rw [uIoc_of_le hs.1] at huI
    exact hu ⟨huI.1.le, huI.2.trans hs.2⟩
  have hEd : ∀ s ∈ Ioo 0 T, HasDerivAt E (-lam * E s) s := fun s hs => by
    have hcontAt : ContinuousAt E s := hEc.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hR : HasDerivAt (fun x => ∫ u in (0)..x, -lam * E u) (-lam * E s) s := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (continuousAt_const.mul hcontAt)
      · exact ((continuousOn_const.mul hEc).mono
          (Icc_subset_Icc le_rfl hs.2.le : Icc 0 s ⊆ Icc 0 T)).intervalIntegrable_of_Icc hs.1.le
      · exact ((continuousOn_const.mul hEc).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo s hs
    refine hR.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with x hx using hEint x hx
  -- hence `E e^{lam s}` is constant, and `E = 0`
  have hE0 : ∀ s ∈ Icc 0 T, E s = 0 := fun s hs => by
    rcases hs.1.eq_or_lt with h | hpos
    · rw [← h]; simp [E]
    have hF : ∀ x ∈ Ioo 0 s, HasDerivAt (fun x => E x * exp (lam * x)) 0 x := fun x hx => by
      have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le hs.2⟩
      have := (hEd x hxT).mul (((hasDerivAt_id x).const_mul lam).exp)
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have hFc : ContinuousOn (fun x => E x * exp (lam * x)) (Icc 0 s) :=
      ((hEc.mono (Icc_subset_Icc le_rfl hs.2)).mul (by fun_prop))
    obtain ⟨x, -, hx⟩ := exists_hasDerivAt_eq_slope (fun x => E x * exp (lam * x)) (fun _ => 0)
      hpos hFc hF
    have hE00 : E 0 = 0 := by simp [E]
    simp only [hE00, zero_mul, sub_zero] at hx
    have : E s * exp (lam * s) = 0 := by
      have := (div_eq_zero_iff.1 hx.symm).resolve_right hpos.ne'
      exact this
    exact (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
  filter_upwards [hae] with s hs hsI
  have := hs hsI
  rw [hE0 s hsI, mul_zero] at this
  exact sub_eq_zero.1 this

/-! ### The cumulative effect -/

theorem response_zero_one (k₁ k₂ c : ℝ) : response 0 k₁ k₂ 1 c = k₁ * c / (k₂ + c) := by
  rw [response_eq]
  simp only [Real.rpow_one, zero_add]
  ring

private lemma measurable_response_comp {c : ℝ → ℝ} (hc : Measurable c) (k₁ k₂ : ℝ) :
    Measurable fun s => response 0 k₁ k₂ 1 (c s) := by
  simp_rw [response_zero_one]
  exact (measurable_const.mul hc).div (measurable_const.add hc)

private lemma abs_response_le {k₁ k₂ c : ℝ} (hk₂ : 0 < k₂) (hc : 0 ≤ c) :
    |response 0 k₁ k₂ 1 c| ≤ |k₁| := by
  rw [response_zero_one, mul_div_assoc, abs_mul]
  have h0 : 0 ≤ c / (k₂ + c) := div_nonneg hc (by linarith)
  have h1 : c / (k₂ + c) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem intervalIntegrable_response_bolusConcentration (hσ : 0 ≤ σ) {k₁ k₂ : ℝ}
    (hk₂ : 0 < k₂) {t d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (a b : ℝ) :
    IntervalIntegrable (fun s => response 0 k₁ k₂ 1 (bolusConcentration lam σ t d s)) volume a b :=
  intervalIntegrable_of_abs_le
    (measurable_response_comp (measurable_bolusConcentration _ _ _ _) _ _)
    (fun s => abs_response_le hk₂ (bolusConcentration_nonneg hσ hd s)) a b

private lemma Iic_last_eq_univ (n : ℕ) : Finset.Iic (Fin.last n) = Finset.univ :=
  Finset.eq_univ_of_forall fun j => Finset.mem_Iic.2 (Fin.le_last j)

-- The last factors: after the last dose `τ = t (last N)`, the concentration is
-- `σ e^{-lam (u - τ)} P` with `P = ∑ d_j e^{lam (t_j - τ)}`.
private lemma integral_response_last (hlam : 0 < lam) (hσ : 0 < σ) {k₁ k₂ : ℝ} (hk₂ : 0 < k₂)
    {t d : Fin (N + 1) → ℝ} (ht : StrictMono t) (hd : ∀ i, 0 ≤ d i) {T : ℝ}
    (hT : t (Fin.last N) ≤ T) :
    ∫ s in (t (Fin.last N))..T, response 0 k₁ k₂ 1 (bolusConcentration lam σ t d s) =
      k₁ / lam * log ((∑ j, d j * exp (lam * (t j - t (Fin.last N))) + k₂ / σ) /
        (∑ j, d j * exp (lam * (t j - T)) + k₂ / σ)) := by
  set τ := t (Fin.last N)
  set P := ∑ j, d j * exp (lam * (t j - τ)) with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => mul_nonneg (hd j) (exp_pos _).le
  have htτ : ∀ j, t j ≤ τ := fun j => ht.monotone (Fin.le_last j)
  have hcu : ∀ u, τ ≤ u → bolusConcentration lam σ t d u = σ * exp (-(lam * (u - τ))) * P := by
    intro u hu
    rw [bolusConcentration_eq, hP, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left ((htτ j).trans hu)]
    have : -(lam * (u - t j)) = -(lam * (u - τ)) + lam * (t j - τ) := by ring
    rw [this, exp_add]
    ring
  set F : ℝ → ℝ := fun u => -(k₁ / lam) * log (k₂ + σ * exp (-(lam * (u - τ))) * P)
  have hpos : ∀ u, 0 < k₂ + σ * exp (-(lam * (u - τ))) * P := fun u => by positivity
  have hFd : ∀ u ∈ Ioo τ T,
      HasDerivAt F (response 0 k₁ k₂ 1 (bolusConcentration lam σ t d u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => k₂ + σ * exp (-(lam * (u - τ))) * P)
        (σ * (exp (-(lam * (u - τ))) * -(lam * 1)) * P) u :=
      ((((((hasDerivAt_id u).sub_const τ).const_mul lam).neg).exp).const_mul σ |>.mul_const P
        |>.const_add k₂)
    have h2 := (h1.log (hpos u).ne').const_mul (-(k₁ / lam))
    refine h2.congr_deriv ?_
    rw [hcu u hu.1.le, response_zero_one]
    field_simp
  have hFc : ContinuousOn F (Icc τ T) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.log (by fun_prop) fun u _ => (hpos u).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hFc hFd
    (intervalIntegrable_response_bolusConcentration hσ.le hk₂ hd τ T)]
  have hQ : ∑ j, d j * exp (lam * (t j - T)) = exp (-(lam * (T - τ))) * P := by
    rw [hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : lam * (t j - T) = -(lam * (T - τ)) + lam * (t j - τ) := by ring
    rw [this, exp_add]
    ring
  rw [hQ]
  simp only [F, sub_self, mul_zero, neg_zero, exp_zero, mul_one]
  have hA : 0 < P + k₂ / σ := by positivity
  have hB : 0 < exp (-(lam * (T - τ))) * P + k₂ / σ := by positivity
  rw [log_div hA.ne' hB.ne']
  have e1 : k₂ + σ * P = σ * (P + k₂ / σ) := by field_simp; ring
  have e2 : k₂ + σ * exp (-(lam * (T - τ))) * P = σ * (exp (-(lam * (T - τ))) * P + k₂ / σ) := by
    field_simp; ring
  rw [e1, e2, log_mul hσ.ne' hA.ne', log_mul hσ.ne' hB.ne']
  ring

-- The recursion of the argument of the logarithm: removing the last dose and taking its time as
-- the final time.
private lemma effectLogArgument_succ (lam k T : ℝ) (t d : Fin (N + 1) → ℝ) :
    effectLogArgument lam k T t d =
      effectLogArgument lam k (t (Fin.last N)) (Fin.init t) (Fin.init d) *
        ((∑ j, d j * exp (lam * (t j - t (Fin.last N))) + k) /
          (∑ j, d j * exp (lam * (t j - T)) + k)) := by
  rw [effectLogArgument, effectLogArgument, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    mul_div_mul_comm]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.sum_Iio_castSucc]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.sum_Iic_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_init_self]
      rfl
  · congr 1
    · rw [Fin.Iio_last_eq_map, Finset.sum_map, Fin.sum_univ_castSucc, sub_self, mul_zero, exp_zero,
        mul_one]
      simp only [Fin.castSuccEmb_apply]
    · rw [Iic_last_eq_univ, Fin.succ_last, Fin.snoc_last]

theorem effectLogArgument_pos {lam k T : ℝ} (hk : 0 < k) {t d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) : 0 < effectLogArgument lam k T t d := by
  refine div_pos (Finset.prod_pos fun i _ => ?_) (Finset.prod_pos fun i _ => ?_)
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.Iio i) =>
      mul_nonneg (hd j) (exp_pos (lam * (t j - t i))).le
    linarith [hd i]
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.Iic i) =>
      mul_nonneg (hd j) (exp_pos (lam * (t j - Fin.snoc (α := fun _ => ℝ) t T i.succ))).le
    linarith

-- The cumulative effect of the superposition, by induction on the number of doses.
theorem integral_response_bolusConcentration (hlam : 0 < lam) (hσ : 0 < σ) {k₂ : ℝ}
    (hk₂ : 0 < k₂) (k₁ : ℝ) :
    ∀ {N : ℕ} (t d : Fin N → ℝ) (T : ℝ), StrictMono t → (∀ i, 0 ≤ t i) → (∀ i, t i ≤ T) →
      (∀ i, 0 ≤ d i) →
      ∫ s in (0)..T, response 0 k₁ k₂ 1 (bolusConcentration lam σ t d s) =
        k₁ / lam * log (effectLogArgument lam (k₂ / σ) T t d) := by
  intro N
  induction N with
  | zero =>
    intro t d T _ _ _ _
    simp [bolusConcentration, effectLogArgument, response_zero_one]
  | succ N ih =>
    intro t d T ht ht0 htT hd
    set τ := t (Fin.last N)
    have hτ0 : 0 ≤ τ := ht0 _
    have hτT : τ ≤ T := htT _
    have hinit : StrictMono (Fin.init t) := fun i j hij =>
      ht (Fin.castSucc_lt_castSucc_iff.2 hij)
    have hih := ih (Fin.init t) (Fin.init d) τ hinit (fun i => ht0 _)
      (fun i => ht.monotone (Fin.le_last _)) (fun i => hd _)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_response_bolusConcentration hσ.le hk₂ hd 0 τ)
      (intervalIntegrable_response_bolusConcentration hσ.le hk₂ hd τ T)]
    have hfirst : ∫ s in (0)..τ, response 0 k₁ k₂ 1 (bolusConcentration lam σ t d s) =
        ∫ s in (0)..τ, response 0 k₁ k₂ 1
          (bolusConcentration lam σ (Fin.init t) (Fin.init d) s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ u : ℝ, u ≠ τ := by rw [ae_iff]; simp
      filter_upwards [hne] with u hu huI
      rw [uIoc_of_le hτ0] at huI
      have hlt : u < τ := lt_of_le_of_ne huI.2 hu
      congr 1
      rw [bolusConcentration, bolusConcentration, Fin.sum_univ_castSucc,
        ite_eq_right (not_le.2 hlt), add_zero]
      rfl
    rw [hfirst, hih, integral_response_last hlam hσ hk₂ ht hd hτT,
      effectLogArgument_succ, log_mul (effectLogArgument_pos (lam := lam) (T := τ)
        (t := Fin.init t) (d := Fin.init d) (by positivity) (fun i => hd _)).ne']
    · ring
    · have hA : 0 < ∑ j, d j * exp (lam * (t j - τ)) + k₂ / σ :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => mul_nonneg (hd j) (exp_pos _).le)
          (by positivity)
      have hB : 0 < ∑ j, d j * exp (lam * (t j - T)) + k₂ / σ :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => mul_nonneg (hd j) (exp_pos _).le)
          (by positivity)
      exact (div_pos hA hB).ne'

-- The cumulative effect of every integrable solution of the bolus equation.
theorem integral_response_of_isBolusSolution (hlam : 0 < lam) (hσ : 0 < σ) {k₂ : ℝ}
    (hk₂ : 0 < k₂) (k₁ : ℝ) {T : ℝ} (hT : 0 ≤ T) {t d : Fin N → ℝ} (ht : StrictMono t)
    (ht0 : ∀ i, 0 ≤ t i) (htT : ∀ i, t i ≤ T) (hd : ∀ i, 0 ≤ d i) {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 T)
    (hsol : ∀ᵐ s, s ∈ Icc 0 T →
      c s = σ * ∑ i, (if t i ≤ s then d i else 0) - lam * ∫ u in (0)..s, c u) :
    ∫ s in (0)..T, response 0 k₁ k₂ 1 (c s) =
      k₁ / lam * log (effectLogArgument lam (k₂ / σ) T t d) := by
  rw [← integral_response_bolusConcentration hlam hσ hk₂ k₁ t d T ht ht0 htT hd]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_eq_bolusConcentration hlam hσ.le hT ht0 hd hc hsol] with s hs hsI
  rw [uIoc_of_le hT] at hsI
  rw [hs ⟨hsI.1.le, hsI.2⟩]

/-! ### Fast clearance -/

-- Along any filter on which every `lam (t_{i+1} - t_i)` tends to infinity, with `t_{N+1} = T`,
-- the argument of the logarithm tends to the fast-clearance objective.
theorem tendsto_effectLogArgument {k T : ℝ} (hk : 0 < k) (d : Fin N → ℝ) {ι : Type*}
    {l : Filter ι} {lam : ι → ℝ} {t : ι → Fin N → ℝ}
    (hpos : ∀ᶠ n in l, 0 < lam n ∧ StrictMono (t n))
    (hgap : ∀ i : Fin N,
      Tendsto (fun n => lam n * (Fin.snoc (α := fun _ => ℝ) (t n) T i.succ - t n i)) l atTop) :
    Tendsto (fun n => effectLogArgument (lam n) k T (t n) d) l
      (𝓝 (fastClearanceObjective k d)) := by
  -- each exponential factor tends to `0`
  have hnum : ∀ i j : Fin N, j < i →
      Tendsto (fun n => exp (lam n * (t n j - t n i))) l (𝓝 0) := by
    intro i j hji
    have hj1 : j.val + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.isLt
    have hsucc : j.succ = Fin.castSucc ⟨j.val + 1, hj1⟩ := Fin.ext rfl
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' l ?_
      (tendsto_neg_atTop_atBot.comp (hgap j)))
    filter_upwards [hpos] with n hn
    have hle : t n ⟨j.val + 1, hj1⟩ ≤ t n i :=
      hn.2.monotone (Fin.mk_le_of_le_val (Nat.succ_le_of_lt hji))
    simp only [Function.comp, hsucc, Fin.snoc_castSucc]
    nlinarith [hn.1]
  have hden : ∀ i j : Fin N, j ≤ i →
      Tendsto (fun n => exp (lam n * (t n j - Fin.snoc (α := fun _ => ℝ) (t n) T i.succ))) l
        (𝓝 0) := by
    intro i j hji
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' l ?_
      (tendsto_neg_atTop_atBot.comp (hgap i)))
    filter_upwards [hpos] with n hn
    have hle : t n j ≤ t n i := hn.2.monotone hji
    simp only [Function.comp]
    nlinarith [hn.1]
  have hN : Tendsto (fun n => ∏ i, (∑ j < i, d j * exp (lam n * (t n j - t n i)) + d i + k)) l
      (𝓝 (∏ i, (d i + k))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have : Tendsto (fun n => ∑ j < i, d j * exp (lam n * (t n j - t n i))) l (𝓝 0) := by
      have := tendsto_finsetSum (Finset.Iio i) fun j hj =>
        (hnum i j (Finset.mem_Iio.1 hj)).const_mul (d j)
      simpa using this
    simpa using (this.add_const (d i)).add_const k
  have hD : Tendsto (fun n => ∏ i, (∑ j ≤ i, d j *
      exp (lam n * (t n j - Fin.snoc (α := fun _ => ℝ) (t n) T i.succ)) + k)) l
      (𝓝 (∏ _i : Fin N, k)) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have : Tendsto (fun n => ∑ j ≤ i, d j *
        exp (lam n * (t n j - Fin.snoc (α := fun _ => ℝ) (t n) T i.succ))) l (𝓝 0) := by
      have := tendsto_finsetSum (Finset.Iic i) fun j hj =>
        (hden i j (Finset.mem_Iic.1 hj)).const_mul (d j)
      simpa using this
    simpa using this.add_const k
  have hlim : fastClearanceObjective k d = (∏ i, (d i + k)) / ∏ _i : Fin N, k := by
    rw [fastClearanceObjective, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
    ring
  rw [hlim]
  exact hN.div hD (Finset.prod_ne_zero_iff.2 fun _ _ => hk.ne')

end Domains.Biology.Biophysics.MetronomicChemotherapy
