/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueBayes
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Auction
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-! # Revenue is at most expected virtual surplus (several independent buyers)

Finitely many buyers have independent values with arbitrary, possibly different, laws `ν i` on
`[0, ∞)`; atoms, unbounded support and laws without a finite mean are allowed. Each law is regular
in the raw sense (`IsRegular (ν i)`: `R_i = revenueCurve (ν i)` concave on `(0, 1]`). Let
`φ_i = rightSlope R_i`, the right derivative of `R_i`, serve as the virtual value in quantile
space, and let `r_i = limitAtZero R_i`, which under these hypotheses is the limit of `R_i` at `0+`
(`tendsto_limitAtZero`).

A mechanism is a measurable allocation rule `p` with `p t i ∈ [0, 1]` and `∑ i, p t i ≤ 1` at every
profile, and payments `x` with each `t ↦ x t i` Bochner integrable under `Measure.pi ν` (joint
integrability). Interim rules are those of `VirtualWelfare`: `interimPayment (Measure.pi ν) x i s`
is the Bochner integral of the report slice `t ↦ x (update t i s) i`. The hypotheses `hIC`
(for almost every type of each buyer, truthful reporting is at least as good as every report in
`[0, ∞)`) and `hIR` (interim utility is nonnegative at almost every type) are stated in terms of
these defined integrals.

**Joint versus slice integrability.** Joint integrability makes the report slice integrable only
at `ν i`-almost every report. At other reports, in particular reports off the support of `ν i`,
the slice may fail to be integrable; its Bochner integral is then `0` by convention, and `hIC`
constrains that value rather than an expected payment. The main theorems assume joint
integrability only and hold as stated. The corollary `integral_sum_payment_le_virtualCDF_of_slices`
adds integrability of every payment slice at every report `s ≥ 0` (the predicate
`HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0)` of the anonymous-pricing bound,
written out); allocation slices are always integrable, being measurable with values in `[0, 1]`.
Under it `interimAlloc` and `interimPayment` are the genuine interim expectations at every legal
report, so `hIC` and `hIR` are the Bayesian incentive and participation constraints: this is the
economic reading.

**Statement** (`integral_sum_payment_le_virtualSurplus`). With independent uniform quantiles
`u ∈ (0, 1]^ι`,

`∫ ∑ i, x t i ∂(Measure.pi ν) ≤ ∑ i, r_i + E [max (0, max_i φ_i (u_i))]`,

and the last expectation equals `∫_{(0, ∞)} (1 - ∏ i, D_i x) dx`, where `D_i x` is the
probability that `φ_i (u_i) ≤ x` (`virtualLaw R_i` of `Iic x`, the right-continuous distribution
function of the virtual value). Replacing `Iic x` by `Iio x` does not change the integral: the two
differ only at the countably many atoms (`integral_one_sub_prod_virtualCDF_strict`), although the
integrands can differ there. The bound compares each eligible mechanism with the same upper
bound, including one endpoint term `r_i` for each buyer. No optimal-revenue supremum is
defined or evaluated here.

**Source.** Jin, Lu, Tang and Xiao, "Tight revenue gaps among simple mechanisms"
(arXiv:1804.00480v2), write `OPT = E [max_i φ_i (b_i)⁺] = ∫_0^∞ (1 - Φ(x)) dx` with
`Φ = ∏ i, Φ_i` the product of the closed distribution functions of the virtual values, citing
Myerson's revenue equivalence, for triangular instances (Appendix B, proof of Lemma 1). This file
proves an upper bound only, for general regular laws and with the endpoint terms.

**Proof.** Bidder `i`'s expected payment is the integral of the interim payment
(`SingleParameter.integral_eq_integral_integral_update`, joint integrability); the single-buyer
bound `integral_payment_le_virtualRevenue_ae` with allocation bound `1` gives
`r_i + ∫_{(0, 1]} φ_i (q) Q_i (V_i q) dq`. The values are realized as `V_j (u_j)` with
independent uniform quantiles (`map_quantileProfile`). Fubini on the product of uniform laws, from
integrability of `φ_i` and boundedness and joint measurability of the allocation (not from slice
integrability), turns the quantile integral into `E [φ_i (u_i) p (V u) i]`
(`integral_virtual_mul_alloc`). Summing, `∑ i, φ_i p_i ≤ max (0, max_i φ_i)` because the
allocations are nonnegative and sum to at most one. The layer-cake formula and independence give
the distribution-function form.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped NNReal
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope quantileLaw virtualLaw)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
  (integrable_integral_update interimAlloc_mem_Icc)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*} [Fintype ι]

/-- Independent uniform quantiles on `(0, 1]`, one for each buyer in `ι`: the product of copies
of `quantileLaw`. -/
noncomputable abbrev quantileProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => quantileLaw

/-- The value profile at a quantile profile: buyer `j` gets `quantilePrice (ν j) (u j)`. -/
noncomputable def quantileProfile (ν : ι → Measure ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun j => quantilePrice (ν j) (u j)

/-- `rightSlope (revenueCurve (ν i)) q`, the right derivative of buyer `i`'s revenue curve at
quantile `q`, used as buyer `i`'s virtual value in quantile space. -/
noncomputable def virtualSlope (ν : ι → Measure ℝ) (i : ι) (q : ℝ) : ℝ :=
  rightSlope (revenueCurve (ν i)) q

/-- `max (0, max_i virtualSlope ν i (u i))`, computed as a supremum in `ℝ≥0`; it is `0` when
`ι` is empty. -/
noncomputable def positiveMaxVirtual (ν : ι → Measure ℝ) (u : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun i => (virtualSlope ν i (u i)).toNNReal : ℝ≥0) : ℝ)

section Basic

variable {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **Independent values from independent uniform quantiles.** If every `ν i` is a probability
law with `ν i (Iio 0) = 0`, the image of `quantileProduct ι` under `quantileProfile ν` is the
product law `Measure.pi ν`. -/
theorem map_quantileProfile (h0 : ∀ i, ν i (Iio 0) = 0) :
    (quantileProduct ι).map (quantileProfile ν) = Measure.pi ν := by
  have : ∀ i, SigmaFinite (quantileLaw.map (quantilePrice (ν i))) := fun i => by
    rw [quantileLaw, map_quantilePrice_restrict_Ioc (h0 i)]; infer_instance
  rw [show quantileProfile ν = fun u j => quantilePrice (ν j) (u j) from rfl,
    Measure.pi_map_pi (μ := fun _ : ι => quantileLaw) fun i => aemeasurable_quantilePrice (h0 i)]
  congr 1
  funext i
  exact map_quantilePrice_restrict_Ioc (h0 i)

theorem aemeasurable_quantileProfile (h0 : ∀ i, ν i (Iio 0) = 0) :
    AEMeasurable (quantileProfile ν) (quantileProduct ι) := by
  exact AEMeasurable.of_eval fun i =>
    (aemeasurable_quantilePrice (h0 i)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ i)

omit [Fintype ι] in
theorem revenueCurve_nonneg' (h0 : ∀ i, ν i (Iio 0) = 0) (i : ι) :
    ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (ν i) x := fun _ hx =>
  mul_nonneg hx.1.le (quantilePrice_nonneg (h0 i) hx.1 hx.2)

omit [Fintype ι] in
theorem integrable_virtualSlope (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    (i : ι) : Integrable (virtualSlope ν i) quantileLaw :=
  integrableOn_rightSlope (hreg i) (revenueCurve_nonneg' h0 i)

theorem integrable_virtualSlope_comp (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    (i : ι) :
    Integrable (fun u : ι → ℝ => virtualSlope ν i (u i)) (quantileProduct ι) := by
  classical
  exact (measurePreserving_eval (fun _ : ι => quantileLaw) i).integrable_comp_of_integrable
    (integrable_virtualSlope h0 hreg i)

end Basic

/-! ### Fubini for one buyer -/

section Fubini

variable [DecidableEq ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **Quantile integral as an expectation over all quantiles.** For regular probability laws on
`[0, ∞)` and an allocation with measurable coordinates and values in `[0, 1]`,
`∫_{(0, 1]} φ_i (q) Q_i (V_i q) dq = E [φ_i (u_i) p (V u) i]`, where
`Q_i = interimAlloc (Measure.pi ν) p i` and `V_i = quantilePrice (ν i)`; the integrand on the
right is integrable. Feasibility `∑ i, p t i ≤ 1` is not used. Fubini is applied to
`(u, q) ↦ φ_i (q) p (update (V u) i (V_i q)) i`, which is integrable on the product because `φ_i`
is integrable and the allocation is bounded and jointly measurable. -/
theorem integral_virtual_mul_alloc (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (i : ι) :
    Integrable (fun u => virtualSlope ν i (u i) * p (quantileProfile ν u) i)
        (quantileProduct ι) ∧
      ∫ u, virtualSlope ν i (u i) * p (quantileProfile ν u) i ∂(quantileProduct ι) =
        ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
          interimAlloc (Measure.pi ν) p i (quantilePrice (ν i) q) := by
  have hW := aemeasurable_quantileProfile h0 (ν := ν)
  have ha : AEStronglyMeasurable (fun u => p (quantileProfile ν u) i) (quantileProduct ι) :=
    ((hpm i).comp_aemeasurable hW).aestronglyMeasurable
  have hf : Integrable (fun u => virtualSlope ν i (u i) * p (quantileProfile ν u) i)
      (quantileProduct ι) := by
    have H := (integrable_virtualSlope_comp h0 hreg i).bdd_mul ha (c := 1)
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp _ i).1]; exact (hp _ i).2)
    simpa only [mul_comm] using H
  refine ⟨hf, ?_⟩
  rw [integral_eq_integral_integral_update (fun _ : ι => quantileLaw) i hf]
  have he (q : ℝ) : (fun u => virtualSlope ν i (Function.update u i q i) *
      p (quantileProfile ν (Function.update u i q)) i) =
      fun u => virtualSlope ν i q * p (Function.update (quantileProfile ν u) i
        (quantilePrice (ν i) q)) i := by
    funext u
    rw [Function.update_self]
    congr 2
    funext j
    by_cases hj : j = i
    · subst j; simp [quantileProfile]
    · simp [quantileProfile, Function.update_of_ne hj]
  simp_rw [he, integral_const_mul]
  have hslice (c : ℝ) : ∫ u, p (Function.update (quantileProfile ν u) i c) i ∂(quantileProduct ι) =
      interimAlloc (Measure.pi ν) p i c := by
    unfold interimAlloc
    have hm' : Measurable (fun t : ι → ℝ => p (Function.update t i c) i) :=
      (hpm i).comp (measurable_update' (a := i) |>.comp (measurable_id.prodMk measurable_const))
    conv_rhs => rw [← map_quantileProfile h0, integral_map hW hm'.aestronglyMeasurable]
  simp_rw [hslice]
  simp only [virtualSlope]
  rfl

end Fubini

/-! ### The positive maximum of the virtual values -/

section PosMax

variable {ν : ι → Measure ℝ}

theorem positiveMaxVirtual_nonneg (u : ι → ℝ) : 0 ≤ positiveMaxVirtual ν u := NNReal.coe_nonneg _

theorem le_positiveMaxVirtual (u : ι → ℝ) (i : ι) :
    virtualSlope ν i (u i) ≤ positiveMaxVirtual ν u :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2
    (Finset.le_sup (f := fun i => (virtualSlope ν i (u i)).toNNReal) (Finset.mem_univ i)))

theorem positiveMaxVirtual_le_iff {u : ι → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    positiveMaxVirtual ν u ≤ x ↔ ∀ i, virtualSlope ν i (u i) ≤ x := by
  rw [positiveMaxVirtual, ← Real.le_toNNReal_iff_coe_le hx, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun i => Real.toNNReal_le_toNNReal_iff hx

theorem positiveMaxVirtual_le_sum_abs (u : ι → ℝ) :
    positiveMaxVirtual ν u ≤ ∑ i, |virtualSlope ν i (u i)| := by
  have hs : 0 ≤ ∑ i, |virtualSlope ν i (u i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine (positiveMaxVirtual_le_iff hs).2 fun i => (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f := fun j => |virtualSlope ν j (u j)|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)

theorem measurable_positiveMaxVirtual : Measurable (positiveMaxVirtual (ι := ι) ν) := by
  have hφ : ∀ i, Measurable fun u : ι → ℝ => (virtualSlope ν i (u i)).toNNReal := fun i =>
    measurable_real_toNNReal.comp ((measurable_derivWithin_Ioi _).comp (measurable_pi_apply i))
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : positiveMaxVirtual (ι := ι) ν = fun _ => 0 := by
      funext u; simp [positiveMaxVirtual, Finset.univ_eq_empty]
    rw [this]; exact measurable_const
  · have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    have : positiveMaxVirtual (ι := ι) ν = fun u =>
        ((Finset.univ.sup' hne fun i => (virtualSlope ν i (u i)).toNNReal : ℝ≥0) : ℝ) := by
      funext u; rw [positiveMaxVirtual, Finset.sup'_eq_sup]
    rw [this]
    refine measurable_coe_nnreal_real.comp ?_
    have := Finset.measurable_sup' hne (f := fun i (u : ι → ℝ) => (virtualSlope ν i (u i)).toNNReal)
      fun i _ => hφ i
    convert this using 1
    ext u
    simp

theorem integrable_positiveMaxVirtual [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    Integrable (positiveMaxVirtual ν) (quantileProduct ι) := by
  have hsum : Integrable (fun u : ι → ℝ => ∑ i, |virtualSlope ν i (u i)|)
      (quantileProduct ι) :=
    integrable_finsetSum _ fun i _ => (integrable_virtualSlope_comp h0 hreg i).abs
  refine hsum.mono measurable_positiveMaxVirtual.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (positiveMaxVirtual_nonneg u), Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  exact positiveMaxVirtual_le_sum_abs u

/-- For weights `w i ≥ 0` with `∑ i, w i ≤ 1`,
`∑ i, φ_i (u_i) w i ≤ max (0, max_i φ_i (u_i))`. -/
theorem sum_virtual_mul_le {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (u : ι → ℝ) : ∑ i, virtualSlope ν i (u i) * w i ≤ positiveMaxVirtual ν u := by
  calc ∑ i, virtualSlope ν i (u i) * w i ≤ ∑ i, positiveMaxVirtual ν u * w i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_positiveMaxVirtual u i) (hw0 i)
    _ = positiveMaxVirtual ν u * ∑ i, w i := by rw [Finset.mul_sum]
    _ ≤ positiveMaxVirtual ν u * 1 :=
        mul_le_mul_of_nonneg_left hw1 (positiveMaxVirtual_nonneg u)
    _ = positiveMaxVirtual ν u := mul_one _

end PosMax

/-! ### The revenue bound -/

variable [DecidableEq ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **Expected payment is bounded by endpoint terms and expected positive virtual surplus.**
Let finitely many independent bidders have nonnegative values with probability laws `ν i`.
Each raw revenue curve `R_i = revenueCurve (ν i)` is concave on `(0, 1]`. The allocation
coordinates are measurable, in `[0, 1]`, and sum to at most one at every profile. Each bidder's
payment is integrable under the product law. For each bidder and almost every true type,
truthful utility is nonnegative and no report `s ≥ 0` earns more utility.
The interim payment is zero by convention at a nonintegrable slice. Write `r_i` for the
right limit of `R_i` at zero and `φ_i` for its right slope. Under independent uniform quantiles
`u_i` in `(0, 1]`, expected total payment is at most `∑ i, r_i + E[max(0, max_i φ_i(u_i))]`. -/
theorem integral_sum_payment_le_virtualSurplus (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {p x : (ι → ℝ) → ι → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1) (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i, ∀ᵐ t ∂ν i, ∀ s, 0 ≤ s →
      t * interimAlloc (Measure.pi ν) p i s - interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ᵐ t ∂ν i,
      0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ ∑ i, limitAtZero (revenueCurve (ν i)) +
      ∫ u, positiveMaxVirtual ν u ∂(quantileProduct ι) := by
  have hcoord := integral_virtual_mul_alloc h0 hreg hpm hp
  have hsingle (i : ι) : ∫ t, x t i ∂(Measure.pi ν) ≤ limitAtZero (revenueCurve (ν i)) +
      ∫ u, virtualSlope ν i (u i) * p (quantileProfile ν u) i ∂(quantileProduct ι) := by
    rw [(hcoord i).2, integral_eq_integral_integral_update ν i (hx i)]
    have hQ := fun t => interimAlloc_mem_Icc ν hpm hp i t
    simpa only [mul_one, interimPayment] using integral_payment_le_virtualRevenue_ae (h0 i) (hreg i)
      (hIC i) (ae_of_all _ hQ) (hIR i) (integrable_integral_update ν i (hx i)) zero_le_one
      (ae_of_all _ fun t => (hQ t).2)
  have hpt : ∫ u, ∑ i, virtualSlope ν i (u i) * p (quantileProfile ν u) i ∂(quantileProduct ι) ≤
      ∫ u, positiveMaxVirtual ν u ∂(quantileProduct ι) :=
    integral_mono (integrable_finsetSum _ fun i _ => (hcoord i).1)
      (integrable_positiveMaxVirtual h0 hreg) fun u =>
        sum_virtual_mul_le (fun i => (hp _ i).1) (hfeas _) u
  rw [integral_finsetSum _ fun i _ => hx i]
  calc ∑ i, ∫ t, x t i ∂(Measure.pi ν)
      ≤ ∑ i, (limitAtZero (revenueCurve (ν i)) +
          ∫ u, virtualSlope ν i (u i) * p (quantileProfile ν u) i ∂(quantileProduct ι)) :=
        Finset.sum_le_sum fun i _ => hsingle i
    _ = ∑ i, limitAtZero (revenueCurve (ν i)) +
          ∫ u, ∑ i, virtualSlope ν i (u i) * p (quantileProfile ν u) i ∂(quantileProduct ι) := by
        rw [Finset.sum_add_distrib, integral_finsetSum _ fun i _ => (hcoord i).1]
    _ ≤ _ := by linarith

/-! ### Distribution-function form -/

omit [Fintype ι] [DecidableEq ι] [∀ i, IsProbabilityMeasure (ν i)] in
/-- The closed distribution function of buyer `i`'s virtual value:
`(virtualLaw R_i).real (Iic x)` is the probability that `φ_i (q) ≤ x` for a uniform quantile
`q ∈ (0, 1]`. -/
theorem virtualLaw_real_Iic (i : ι) (x : ℝ) :
    (virtualLaw (revenueCurve (ν i))).real (Iic x) =
      quantileLaw.real {q | virtualSlope ν i q ≤ x} := by
  have hm : Measurable (rightSlope (revenueCurve (ν i))) := measurable_derivWithin_Ioi _
  rw [virtualLaw, measureReal_def, Measure.map_apply hm measurableSet_Iic, ← measureReal_def]
  rfl

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (ν i)] in
/-- **Layer cake and independence.** For regular probability laws on `[0, ∞)`,
`E [max (0, max_i φ_i (u_i))] = ∫_{(0, ∞)} (1 - ∏ i, D_i x) dx` with the closed distribution
functions `D_i x = (virtualLaw R_i).real (Iic x)`. Neither side is identified with an optimal
revenue. -/
theorem integral_positiveMaxVirtual_eq [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    ∫ u, positiveMaxVirtual ν u ∂(quantileProduct ι) =
      ∫ x in Ioi 0, (1 - ∏ i, (virtualLaw (revenueCurve (ν i))).real (Iic x)) := by
  rw [(integrable_positiveMaxVirtual h0 hreg).integral_eq_integral_meas_lt
    (ae_of_all _ positiveMaxVirtual_nonneg)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hset : {u : ι → ℝ | x < positiveMaxVirtual ν u} =
      (univ.pi fun i => {q | virtualSlope ν i q ≤ x})ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_pi, mem_univ, true_implies]
    rw [← not_le, positiveMaxVirtual_le_iff (le_of_lt hx)]
  have hm : MeasurableSet (univ.pi fun i => {q | virtualSlope ν i q ≤ x}) :=
    MeasurableSet.univ_pi fun i => measurableSet_le (measurable_derivWithin_Ioi _) measurable_const
  rw [hset, probReal_compl_eq_one_sub hm, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [virtualLaw_real_Iic, measureReal_def]

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (ν i)] in
/-- The strict distribution functions `(virtualLaw R_i).real (Iio x)` give the same integral over
`(0, ∞)` as the closed ones: the integrands differ only at the countably many atoms of the virtual
laws, though they can differ there. -/
theorem integral_one_sub_prod_virtualCDF_strict :
    ∫ x in Ioi 0, (1 - ∏ i, (virtualLaw (revenueCurve (ν i))).real (Iic x)) =
      ∫ x in Ioi 0, (1 - ∏ i, (virtualLaw (revenueCurve (ν i))).real (Iio x)) := by
  have hC : ∀ i, {x : ℝ | (virtualLaw (revenueCurve (ν i))) {y | x ≤ y} ≠
      (virtualLaw (revenueCurve (ν i))) {y | x < y}}.Countable := fun i =>
    countable_meas_le_ne_meas_lt (virtualLaw (revenueCurve (ν i))) id
  have hnull : volume (⋃ i, {x : ℝ | (virtualLaw (revenueCurve (ν i))) {y | x ≤ y} ≠
      (virtualLaw (revenueCurve (ν i))) {y | x < y}}) = 0 :=
    (countable_iUnion hC).measure_zero volume
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx _
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : (virtualLaw (revenueCurve (ν i))) {y | x ≤ y} =
      (virtualLaw (revenueCurve (ν i))) {y | x < y} := by
    by_contra h
    exact hx (mem_iUnion.2 ⟨i, h⟩)
  have h1 : (virtualLaw (revenueCurve (ν i))).real (Iic x) =
      1 - (virtualLaw (revenueCurve (ν i))).real {y | x < y} := by
    rw [← probReal_compl_eq_one_sub (s := {y : ℝ | x < y})
      (measurableSet_lt measurable_const measurable_id)]
    congr 1; ext y; simp
  have h2 : (virtualLaw (revenueCurve (ν i))).real (Iio x) =
      1 - (virtualLaw (revenueCurve (ν i))).real {y | x ≤ y} := by
    rw [← probReal_compl_eq_one_sub (s := {y : ℝ | x ≤ y})
      (measurableSet_le measurable_const measurable_id)]
    congr 1; ext y; simp
  rw [h1, h2, measureReal_def, measureReal_def, he]

/-- **Distribution-function bound for total payment.**
Let finitely many independent bidders have nonnegative values with probability laws `ν i`.
Each raw revenue curve `R_i = revenueCurve (ν i)` is concave on `(0, 1]`. The allocation
coordinates are measurable, in `[0, 1]`, and sum to at most one at every profile. Each bidder's
payment is integrable under the product law. For each bidder and almost every true type,
truthful utility is nonnegative and no report `s ≥ 0` earns more utility.
Interim payments are Bochner integrals; a nonintegrable report slice has integral zero.
Write `r_i` for the right limit of `R_i` at zero and `D_i(z)` for the probability that
its right slope at a uniform quantile in `(0, 1]` is at most `z`. Expected total payment is
at most `∑ i, r_i + ∫_{(0, ∞)} (1 - ∏ i, D_i(z)) dz`. -/
theorem integral_sum_payment_le_virtualCDF (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {p x : (ι → ℝ) → ι → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1) (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i, ∀ᵐ t ∂ν i, ∀ s, 0 ≤ s →
      t * interimAlloc (Measure.pi ν) p i s - interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ᵐ t ∂ν i,
      0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ ∑ i, limitAtZero (revenueCurve (ν i)) +
      ∫ x in Ioi 0, (1 - ∏ i, (virtualLaw (revenueCurve (ν i))).real (Iic x)) := by
  rw [← integral_positiveMaxVirtual_eq h0 hreg]
  exact integral_sum_payment_le_virtualSurplus h0 hreg hpm hp hfeas hx hIC hIR

/-- **Distribution-function bound with integrable report slices.**
Let finitely many independent bidders have nonnegative values with probability laws `ν i`.
Each raw revenue curve `R_i = revenueCurve (ν i)` is concave on `(0, 1]`. The allocation
coordinates are measurable, in `[0, 1]`, and sum to at most one at every profile. Each bidder's
payment is integrable under the product law. For each bidder and almost every true type,
truthful utility is nonnegative and no report `s ≥ 0` earns more utility.
Assume also that each payment slice is integrable at every nonnegative report. Its interim
payment is then an actual expectation at every such report.
Write `r_i` for the right limit of `R_i` at zero and `D_i(z)` for the probability that
its right slope at a uniform quantile in `(0, 1]` is at most `z`. Expected total payment is
at most `∑ i, r_i + ∫_{(0, ∞)} (1 - ∏ i, D_i(z)) dz`. -/
theorem integral_sum_payment_le_virtualCDF_of_slices (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {p x : (ι → ℝ) → ι → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1) (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : ∀ i, ∀ s, 0 ≤ s → Integrable (fun t => x (Function.update t i s) i) (Measure.pi ν))
    (hIC : ∀ i, ∀ᵐ t ∂ν i, ∀ s, 0 ≤ s →
      t * interimAlloc (Measure.pi ν) p i s - interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ᵐ t ∂ν i,
      0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ ∑ i, limitAtZero (revenueCurve (ν i)) +
      ∫ x in Ioi 0, (1 - ∏ i, (virtualLaw (revenueCurve (ν i))).real (Iic x)) :=
  integral_sum_payment_le_virtualCDF h0 hreg hpm hp hfeas hx hIC hIR

/-- For probability laws `ν i` and an allocation with measurable coordinates and values in
`[0, 1]`, the allocation slice `t ↦ p (update t i s) i` is integrable at every report `s`, so
allocations need no slice hypothesis. -/
theorem integrable_allocSlice_pi {p : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (i : ι) (s : ℝ) :
    Integrable (fun t => p (Function.update t i s) i) (Measure.pi ν) :=
  Integrable.of_bound ((hpm i).comp (measurable_update' (a := i) |>.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp _ i).1]; exact (hp _ i).2)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
