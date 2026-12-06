/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The general-law ex ante bounds on an unbounded law and an atomic auction

`ProbabilityTheory.paretoMeasure 1 1` is the equal-revenue law: it has the Lebesgue density
`1 / x²` on `[1, ∞)` (and `0` below `1`), the tail `P(V ≥ c) = 1 / c` for `c ≥ 1`, unbounded
support and no finite mean (`not_integrable_id_pareto`). Every price `c ≥ 1` earns `1`, so the
constant curve `1` lies above all feasible posted prices.

* The single-agent bound applies to the posted price `2` on this law and holds with equality:
  the price earns `1 = R (∫ Q)`.
* The auction bound applies to a sequential posted-price auction for two bidders: bidder `0`,
  with the two-atom law `(δ₀ + δ₂) / 2`, is offered `2` first and buys at equality; if bidder `0`
  declines, the equal-revenue bidder `1` is offered `2`. Only bidder `0`'s law is atomic; bidder
  `1`'s law has a density but no finite mean. Ex post, bidder `1`'s allocation at its own report
  `2` depends on bidder `0`'s realized report: it wins against the report `0` and loses against
  the report `2`. Its interim allocation, averaged over bidder `0`'s law, is `1 / 2` at every
  report at least `2` and `0` below; it depends on that law, not on a realized value. The auction
  earns `3 / 2`, and the bound gives at most `2`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxationGeneralUnbounded

open MeasureTheory Set ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-! ### The equal-revenue law -/

private noncomputable abbrev par : Measure ℝ := paretoMeasure 1 1

private instance : IsProbabilityMeasure par :=
  isProbabilityMeasure_paretoMeasure one_pos one_pos

private theorem par_Iio_zero : par (Iio 0) = 0 := by
  rw [show par = volume.withDensity (paretoPDF 1 1) from rfl,
    withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le zero_le_one

private theorem paretoPDFReal_eq {x : ℝ} (hx : 1 ≤ x) : paretoPDFReal 1 1 x = x ^ (-2 : ℝ) := by
  simp only [paretoPDFReal, hx, ite_true, Real.one_rpow, one_mul]
  norm_num

private theorem par_real_Ici {c : ℝ} (hc : 1 ≤ c) : par.real (Ici c) = c⁻¹ := by
  have hc0 : 0 < c := by linarith
  have hEq : EqOn (paretoPDFReal 1 1) (fun x => x ^ (-2 : ℝ)) (Ioi c) := fun x hx =>
    paretoPDFReal_eq (hc.trans (le_of_lt hx))
  have hint : IntegrableOn (paretoPDFReal 1 1) (Ici c) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((integrableOn_Ioi_rpow_iff hc0).2 (by norm_num)).congr_fun hEq.symm measurableSet_Ioi
  rw [measureReal_def, show par = volume.withDensity (paretoPDF 1 1) from rfl,
    withDensity_apply _ measurableSet_Ici]
  change (∫⁻ x in Ici c, ENNReal.ofReal (paretoPDFReal 1 1 x)).toReal = c⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => paretoPDFReal_nonneg zero_le_one zero_le_one x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ =>
      paretoPDFReal_nonneg zero_le_one zero_le_one x),
    integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi hEq,
    integral_Ioi_rpow_of_lt (by norm_num) hc0]
  norm_num [Real.rpow_neg_one]

/-- **No finite mean.** The value is not integrable under the equal-revenue law. -/
theorem not_integrable_id_pareto : ¬ Integrable (fun x : ℝ => x) (paretoMeasure 1 1) := by
  intro h
  rw [paretoMeasure, integrable_withDensity_iff_integrable_smul' (f := paretoPDF 1 1)
    (measurable_paretoPDFReal 1 1).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi 1) := by
    refine h.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : x ≠ 0 := by linarith [hx.out]
    simp only [paretoPDF, paretoPDFReal_eq hx1, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_add_one hx0]
    norm_num
  exact absurd ((integrableOn_Ioi_rpow_iff one_pos).1 h1) (by norm_num)

/-- Every posted price earns at most `1` against the equal-revenue law. -/
private theorem par_majorized {c q : ℝ} (hc : 0 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1)
    (hcq : q ≤ par.real (Ici c)) : c * q ≤ 1 := by
  rcases le_or_gt c 1 with h | h
  · nlinarith [hq.1, hq.2]
  · rw [par_real_Ici h.le] at hcq
    calc c * q ≤ c * c⁻¹ := mul_le_mul_of_nonneg_left hcq hc
      _ = 1 := mul_inv_cancel₀ (by linarith)

/-! ### Posted prices with buying at equality -/

/-- Allocation `α` at or above the price `c`. -/
private noncomputable def ppAlloc (c α t : ℝ) : ℝ := if c ≤ t then α else 0

private theorem isIncentiveCompatibleOn_pp {c α : ℝ} (hα : 0 ≤ α) (b : ℝ) :
    IsIncentiveCompatibleOn (ppAlloc c α) (fun t => c * ppAlloc c α t) 0 b := by
  intro s _ t _
  simp only [truthfulUtility, ppAlloc]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · nlinarith [mul_nonneg hα (sub_nonneg.2 (not_le.1 h2).le)]
  · nlinarith [mul_nonneg hα (sub_nonneg.2 h2)]
  · simp

private theorem measurable_ppAlloc (c α : ℝ) : Measurable (ppAlloc c α) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem integrable_of_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le
    (hC t))

/-! ### Single agent: the posted price `2` on the equal-revenue law -/

-- The single-agent bound with the constant curve `1`.
example : ∫ t, 2 * ppAlloc 2 1 t ∂par ≤ (fun _ : ℝ => (1 : ℝ)) (∫ t, ppAlloc 2 1 t ∂par) :=
  integral_payment_le_of_concave_general par_Iio_zero (isIncentiveCompatibleOn_pp zero_le_one)
    (fun t _ => by unfold ppAlloc; split_ifs <;> norm_num)
    (by norm_num [truthfulUtility, ppAlloc])
    (integrable_of_bound ((measurable_ppAlloc 2 1).const_mul 2) (C := 2) fun t => by
      unfold ppAlloc; split_ifs <;> norm_num)
    (concaveOn_const _ (convex_Icc 0 1))
    fun c hc q hq hcq => par_majorized hc hq hcq

-- The bound is attained: the price `2` sells with probability `1 / 2` and earns `1`.
example : ∫ t, 2 * ppAlloc 2 1 t ∂par = 1 := by
  have : (fun t => 2 * ppAlloc 2 1 t) = (Ici 2).indicator fun _ => (2 : ℝ) := by
    funext t
    simp [ppAlloc, Set.indicator, mem_Ici]
  rw [this, integral_indicator_const _ measurableSet_Ici, par_real_Ici (by norm_num)]
  norm_num

/-! ### Two bidders: a sequential posted-price auction -/

/-- The law `(δ₀ + δ₂) / 2`. -/
private noncomputable abbrev atoms : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac 2

private instance : IsProbabilityMeasure atoms :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

open Classical in
private theorem atoms_apply {s : Set ℝ} (hs : MeasurableSet s) :
    atoms.real s = (if (0 : ℝ) ∈ s then (2⁻¹ : ℝ) else 0) + (if (2 : ℝ) ∈ s then 2⁻¹ else 0) := by
  have hh : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;>
    simp [measureReal_def, Measure.dirac_apply' _ hs, h0, h2, ENNReal.inv_two_add_inv_two, hh]

private theorem atoms_majorized {c q : ℝ} (hc : 0 ≤ c) (_hq : q ∈ Icc (0 : ℝ) 1)
    (hcq : q ≤ atoms.real (Ici c)) : c * q ≤ 1 := by
  rw [atoms_apply measurableSet_Ici] at hcq
  simp only [mem_Ici] at hcq
  rcases eq_or_lt_of_le hc with h0 | h0
  · rw [← h0]; norm_num
  · simp only [show ¬ (c ≤ 0) from not_le.2 h0, ite_false, zero_add] at hcq
    split_ifs at hcq with h2
    · nlinarith
    · nlinarith

private noncomputable abbrev ν : Fin 2 → Measure ℝ := ![atoms, par]

private instance instν (i : Fin 2) : IsProbabilityMeasure (ν i) := by
  fin_cases i
  · show IsProbabilityMeasure atoms; infer_instance
  · show IsProbabilityMeasure par; infer_instance

/-- Bidder `0` is offered `2`; if it declines, bidder `1` is offered `2`. -/
private noncomputable def spmAlloc (t : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![if 2 ≤ t 0 then 1 else 0, if t 0 < 2 ∧ 2 ≤ t 1 then 1 else 0]

private theorem spmAlloc_mem (t : Fin 2 → ℝ) (i : Fin 2) : spmAlloc t i ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp only [spmAlloc] <;> split_ifs <;> norm_num

private theorem measurable_spmAlloc (i : Fin 2) : Measurable fun t => spmAlloc t i := by
  fin_cases i
  · exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  · exact Measurable.ite ((measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply 1))) measurable_const
      measurable_const

private theorem interimPayment_spm (i : Fin 2) (s : ℝ) :
    interimPayment (Measure.pi ν) (fun t i => 2 * spmAlloc t i) i s =
      2 * interimAlloc (Measure.pi ν) spmAlloc i s := by
  unfold interimPayment interimAlloc
  exact integral_const_mul _ _

private theorem interimAlloc_spm (i : Fin 2) :
    interimAlloc (Measure.pi ν) spmAlloc i = ppAlloc 2 (if i = 0 then 1 else 2⁻¹) := by
  funext s
  unfold interimAlloc
  fin_cases i
  · simp [spmAlloc, ppAlloc]
  · simp only [spmAlloc, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    unfold ppAlloc
    by_cases hs : 2 ≤ s
    · simp only [hs, and_true, ite_true, show ¬ ((1 : Fin 2) = 0) by decide, ite_false]
      have : (fun t : Fin 2 → ℝ => if t 0 < 2 then (1 : ℝ) else 0) =
          (Function.eval 0 ⁻¹' Iio 2).indicator 1 := by
        funext t; simp [Set.indicator]
      rw [this, integral_indicator_one (measurableSet_Iio.preimage (measurable_pi_apply 0)),
        measureReal_def, (measurePreserving_eval ν 0).measure_preimage
          measurableSet_Iio.nullMeasurableSet, ← measureReal_def]
      simp only [ν, Matrix.cons_val_zero]
      rw [atoms_apply measurableSet_Iio]
      norm_num
    · simp [hs]

private theorem integrable_pi_of_mem {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (hb : ∀ t, g t ∈ Icc (0 : ℝ) 2) : Integrable g (Measure.pi ν) :=
  Integrable.of_bound hg.aestronglyMeasurable 2 (ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (hb t).1]; exact (hb t).2)

private theorem ν_Iio_zero (i : Fin 2) : ν i (Iio 0) = 0 := by
  fin_cases i
  · simp [ν]
  · exact par_Iio_zero

private theorem ν_majorized (i : Fin 2) (c : ℝ) (hc : 0 ≤ c) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (hcq : q ≤ (ν i).real (Ici c)) : c * q ≤ (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) i q := by
  fin_cases i
  · exact atoms_majorized hc hq hcq
  · exact par_majorized hc hq hcq

private theorem spm_le_exAnteRevenue :
    ∫ t, ∑ i, 2 * spmAlloc t i ∂(Measure.pi ν) ≤ exAnteRevenue fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ) :=
  integral_sum_payment_le_exAnteRevenue_general ν ν_Iio_zero measurable_spmAlloc spmAlloc_mem
    (fun t => by
      simp only [Fin.sum_univ_two, spmAlloc, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h1 h2 h2 <;> first | exact absurd h2.1 (not_lt.2 h1) | norm_num)
    (fun i => integrable_pi_of_mem ((measurable_spmAlloc i).const_mul 2) fun t =>
      ⟨by linarith [(spmAlloc_mem t i).1], by linarith [(spmAlloc_mem t i).2]⟩)
    (fun i b => by
      rw [show interimPayment (Measure.pi ν) (fun t i => 2 * spmAlloc t i) i =
          fun s => 2 * interimAlloc (Measure.pi ν) spmAlloc i s from
            funext (interimPayment_spm i), interimAlloc_spm]
      exact isIncentiveCompatibleOn_pp (by split_ifs <;> norm_num) b)
    (fun i => by
      rw [truthfulUtility, interimPayment_spm, interimAlloc_spm]
      norm_num [ppAlloc])
    (fun _ => concaveOn_const _ (convex_Icc 0 1)) ν_majorized
    (bddAbove_exAnteValues fun _ => ⟨1, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)

-- The general auction bound, made numeric: the sequential posted-price auction earns at most `2`.
example : ∫ t, ∑ i, 2 * spmAlloc t i ∂(Measure.pi ν) ≤ 2 := by
  refine spm_le_exAnteRevenue.trans (exAnteRevenue_le fun q _ => ?_)
  simp only [Fin.sum_univ_two]
  norm_num

-- The auction's revenue: bidder `0` buys at the atom `2` with probability `1 / 2`, and bidder `1`
-- buys with probability `1 / 2 · 1 / 2`.
example : ∫ t, ∑ i, 2 * spmAlloc t i ∂(Measure.pi ν) = 3 / 2 := by
  have e0 : (fun t : Fin 2 → ℝ => 2 * spmAlloc t 0) =
      (Function.eval 0 ⁻¹' Ici 2).indicator fun _ => (2 : ℝ) := by
    funext t
    by_cases h : (2 : ℝ) ≤ t 0 <;> simp [spmAlloc, Set.indicator, h]
  have e1 : (fun t : Fin 2 → ℝ => 2 * spmAlloc t 1) =
      (univ.pi ![Iio 2, Ici 2]).indicator fun _ => (2 : ℝ) := by
    funext t
    by_cases h : t 0 < 2 ∧ 2 ≤ t 1 <;> simp [spmAlloc, Set.indicator, Fin.forall_fin_two, h]
  have hm : MeasurableSet (univ.pi ![Iio (2 : ℝ), Ici 2]) := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i
    · exact measurableSet_Iio
    · exact measurableSet_Ici
  rw [integral_finsetSum _ fun i _ => integrable_pi_of_mem ((measurable_spmAlloc i).const_mul 2)
      fun t => ⟨by linarith [(spmAlloc_mem t i).1], by linarith [(spmAlloc_mem t i).2]⟩,
    Fin.sum_univ_two, e0, e1,
    integral_indicator_const _ (measurableSet_Ici.preimage (measurable_pi_apply 0)),
    integral_indicator_const _ hm, measureReal_def,
    (measurePreserving_eval ν 0).measure_preimage measurableSet_Ici.nullMeasurableSet,
    ← measureReal_def, measureReal_def (s := univ.pi _), Measure.pi_pi, Fin.prod_univ_two,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [atoms_apply measurableSet_Ici, atoms_apply measurableSet_Iio, par_real_Ici (by norm_num)]
  norm_num

-- The interim allocation of bidder `1` is `1 / 2` at reports at or above `2`: it depends on
-- bidder `0`'s atomic law, which declines with probability `1 / 2`.
example : interimAlloc (Measure.pi ν) spmAlloc 1 2 = 1 / 2 := by
  rw [interimAlloc_spm]
  simp [ppAlloc]

-- Below the threshold report `2` bidder `1` never wins.
example : interimAlloc (Measure.pi ν) spmAlloc 1 1 = 0 := by
  rw [interimAlloc_spm]
  simp [ppAlloc]

-- Ex post, bidder `1`'s allocation at its own report `2` depends on bidder `0`'s realized report.
example : spmAlloc ![0, 2] 1 = 1 ∧ spmAlloc ![2, 2] 1 = 0 := by
  simp [spmAlloc]

/-! ### The equal-revenue law has a density but no finite mean -/

-- The law is Lebesgue measure with the density `paretoPDF 1 1`: `1 / x²` on `[1, ∞)`, `0` below.
example : paretoMeasure 1 1 = volume.withDensity (paretoPDF 1 1) := rfl

example : paretoPDFReal 1 1 2 = 1 / 4 ∧ paretoPDFReal 1 1 (1 / 2) = 0 := by
  refine ⟨by rw [paretoPDFReal_eq (by norm_num)]; norm_num [Real.rpow_neg, Real.rpow_two], ?_⟩
  simp [paretoPDFReal]
  norm_num

-- The tail at a real price, and the absence of a finite mean.
example : par.real (Ici 4) = 1 / 4 := by rw [par_real_Ici (by norm_num)]; norm_num

example : ¬ Integrable (fun x : ℝ => x) (paretoMeasure 1 1) := not_integrable_id_pareto

/-! ### Interim allocation under another law for bidder `0` -/

/-- Bidder `0` now has the point mass at `0`, which always declines the price `2`. -/
private noncomputable abbrev ν' : Fin 2 → Measure ℝ := ![Measure.dirac 0, par]

private instance instν' (i : Fin 2) : IsProbabilityMeasure (ν' i) := by
  fin_cases i
  · show IsProbabilityMeasure (Measure.dirac (0 : ℝ)); infer_instance
  · show IsProbabilityMeasure par; infer_instance

-- Same rule, same report `2` for bidder `1`, different law of bidder `0`: the interim allocation
-- is `1`, not `1 / 2`.
example : interimAlloc (Measure.pi ν') spmAlloc 1 2 = 1 := by
  unfold interimAlloc
  simp only [spmAlloc, Matrix.cons_val_one, Matrix.cons_val_zero,
    Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), le_refl,
    and_true]
  have : (fun t : Fin 2 → ℝ => if t 0 < 2 then (1 : ℝ) else 0) =
      (Function.eval 0 ⁻¹' Iio 2).indicator 1 := by
    funext t; simp [Set.indicator]
  rw [this, integral_indicator_one (measurableSet_Iio.preimage (measurable_pi_apply 0)),
    measureReal_def, (measurePreserving_eval ν' 0).measure_preimage
      measurableSet_Iio.nullMeasurableSet, ← measureReal_def]
  simp [ν', measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

end MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxationGeneralUnbounded
