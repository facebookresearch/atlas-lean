/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.RevenueCurve
public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Optimal auction revenue is at most the ex ante relaxation

Finitely many bidders have independent values, bidder `i`'s value having a continuous
positive density `f i` on `[a i, b i]` with `∫ f i = 1`. A mechanism is a measurable
allocation rule `p` with values in `[0, 1]` and an integrable payment rule `x` on value
profiles; it is *ex post feasible* when `∑ i, p t i ≤ 1` at every profile `t`. Its interim
rules are `interimAlloc` and `interimPayment` of `VirtualWelfare`.
Joint payment integrability supplies integrable slices for almost every own report. The formal
incentive and rent hypotheses concern the displayed Bochner interim rules at every legal report.
For their usual economic interpretation, each such slice must be integrable; otherwise the
Bochner interim payment at that exceptional report is zero by convention.

If the mechanism is Bayesian incentive compatible and interim individually rational for the
lowest type of every bidder, then its expected revenue is at most `∑ i, R i (q i)`, where
`q i = E[p i]` is bidder `i`'s ex ante sale probability and `R i` is any concave majorant of
bidder `i`'s posted-price revenues with `R i 0 ≥ 0` (`integral_sum_payment_le_sum`). The
vector `q` is ex ante feasible, so the revenue is at most the ex ante relaxation
(`integral_sum_payment_le_exAnteRevenue`): Alaei, Hartline, Niazadeh, Pountourakis and Yuan,
*Games Econ. Behav.* 118 (2019), §2, "the revenue of the ex ante relaxation … gives an upper
bound on the revenue of the optimal auction". For regular bidders `R i` is the revenue curve
(`integral_sum_payment_le_exAnteRevenue_of_regular`).

The proof relaxes exactly one constraint: ex post feasibility is used only through
`∑ i, q i ≤ 1`. Each bidder's revenue is bounded by the single-agent theorem
`integral_payment_mul_density_le_of_concave` applied to its interim rules.

Scope: continuous positive densities on compact intervals (no atoms, bounded support). The
relaxation is a bound, not a mechanism: in the two-uniform client of the test module the bound is
`1/2`, while the ex ante optimum `(1/2, 1/2)` would sell two items with probability `1/4`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Overwriting coordinate `i` with an independent draw from the `i`-th law preserves a
finite product of probability measures (the same argument as in `VirtualWelfare`, where the
lemma is private). -/
theorem measurePreserving_update_pi' (ν : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi ν).prod (ν i)) (Measure.pi ν) := by
  have hMeas : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) :=
    measurable_update'
  refine ⟨hMeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hMeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (pi univ s)
      = pi univ (Function.update s i univ) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_prod, mem_pi, mem_univ]
    constructor
    · intro h
      refine ⟨fun j _ => ?_, by simpa [Function.update] using h i trivial⟩
      by_cases hj : j = i
      · simp [Function.update, hj]
      · have hj' := h j trivial
        simpa [Function.update, hj] using hj'
    · rintro ⟨h1, h2⟩ j _
      by_cases hj : j = i
      · rw [hj]
        simpa [Function.update] using h2
      · have hj' := h1 j trivial
        simpa [Function.update, hj] using hj'
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : (∏ j, ν j (Function.update s i univ j)) =
      ∏ j ∈ Finset.univ.erase i, ν j (s j) := by
    rw [← Finset.prod_erase_mul _ _ (a := i) (Finset.mem_univ i)]
    have h1 : Function.update s i univ i = univ := by simp [Function.update]
    rw [h1, measure_univ, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h2 : Function.update s i univ j = s j := by simp [Function.update, hji]
    rw [h2]
  rw [hprod]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

/-- **Marginalization.** Under a finite product of probability measures on `ℝ`, the integral
of an integrable profile function is the integral, against the `i`-th law, of its integral
with coordinate `i` overwritten. -/
theorem integral_eq_integral_integral_update' (ν : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (i : ι) {g : (ι → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi ν)) :
    ∫ t, g t ∂(Measure.pi ν) =
      ∫ s, (∫ t, g (Function.update t i s) ∂(Measure.pi ν)) ∂(ν i) := by
  have hmp := measurePreserving_update_pi' ν i
  have hF : Integrable (fun p : (ι → ℝ) × ℝ => g (Function.update p.1 i p.2))
      ((Measure.pi ν).prod (ν i)) :=
    hmp.integrable_comp_of_integrable hg
  have hfm : AEStronglyMeasurable g
      (((Measure.pi ν).prod (ν i)).map
        (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)) := by
    rw [hmp.map_eq]
    exact hg.aestronglyMeasurable
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hfm]
  exact integral_prod_symm _ hF

/-- **The marginalized slice is integrable.** For an integrable profile function `g`, the
function `s ↦ ∫ g (update t i s) d(∏ ν)` is integrable against the `i`-th law. -/
theorem integrable_integral_update (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (i : ι) {g : (ι → ℝ) → ℝ} (hg : Integrable g (Measure.pi ν)) :
    Integrable (fun s => ∫ t, g (Function.update t i s) ∂(Measure.pi ν)) (ν i) :=
  ((measurePreserving_update_pi' ν i).integrable_comp_of_integrable hg).integral_prod_right

omit [Fintype ι] [DecidableEq ι] in
/-- Integration against the value law is the interval integral against the density. -/
theorem integral_valueLaw_eq_intervalIntegral (f : ι → ℝ → ℝ) (a b : ι → ℝ) (i : ι)
    (hab : a i < b i) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (h : ℝ → ℝ) :
    ∫ s, h s ∂(valueLaw f a b i) = ∫ s in a i..b i, h s * f i s := by
  have hAE : AEMeasurable (fun t => ENNReal.ofReal (f i t))
      (volume.restrict (Icc (a i) (b i))) :=
    (hfc.aemeasurable measurableSet_Icc).ennreal_ofReal
  have htop : ∀ᵐ s ∂(volume.restrict (Icc (a i) (b i))), ENNReal.ofReal (f i s) < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  unfold valueLaw
  rw [integral_withDensity_eq_integral_toReal_smul₀ hAE htop]
  have hae : ∀ᵐ s ∂(volume.restrict (Icc (a i) (b i))),
      (ENNReal.ofReal (f i s)).toReal • h s = h s * f i s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [ENNReal.toReal_ofReal (hfpos s hs).le, smul_eq_mul, mul_comm]
  have hIcc : (∫ s in Icc (a i) (b i), h s * f i s ∂volume) = ∫ s in a i..b i, h s * f i s := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  exact (integral_congr_ae hae).trans hIcc

/-- **Interim allocations are probabilities.** For a measurable allocation rule with values
in `[0, 1]` and a product of probability laws, every interim allocation is in `[0, 1]`. -/
theorem interimAlloc_mem_Icc (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {p : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (i : ι) (s : ℝ) :
    interimAlloc (Measure.pi ν) p i s ∈ Icc (0 : ℝ) 1 := by
  unfold interimAlloc
  have hmeas : Measurable fun t => p (Function.update t i s) i :=
    (hpm i).comp (measurable_update' (a := i) |>.comp (measurable_id.prodMk measurable_const))
  have hint : Integrable (fun t => p (Function.update t i s) i) (Measure.pi ν) := by
    refine Integrable.of_bound (C := 1) hmeas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hp (Function.update t i s) i).1, (hp (Function.update t i s) i).2]
  refine ⟨integral_nonneg fun t => (hp _ i).1, ?_⟩
  calc ∫ t, p (Function.update t i s) i ∂(Measure.pi ν) ≤ ∫ _t, (1 : ℝ) ∂(Measure.pi ν) :=
        integral_mono hint (integrable_const 1) fun t => (hp _ i).2
    _ = 1 := by simp

variable (f : ι → ℝ → ℝ) (a b : ι → ℝ)

/-- **Per-bidder revenue bound.** Under the hypotheses of `integral_sum_payment_le_sum`,
bidder `i`'s expected payment is at most `R i` at its ex ante sale probability.
Joint payment integrability is enough for the inequality on the Bochner interim rules. Reading
all report-specific payments as expectations also requires integrability at every legal report. -/
theorem integral_payment_le_revenueBound (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i))
    {R : ι → ℝ → ℝ} (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) (hR0 : ∀ i, 0 ≤ R i 0)
    (hRv : ∀ i, ∀ v ∈ Icc (a i) (b i),
      v * survival (f i) (a i) v ≤ R i (survival (f i) (a i) v)) (i : ι) :
    ∫ t, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      R i (∫ t, p t i ∂(Measure.pi (valueLaw f a b))) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  set μ := Measure.pi (valueLaw f a b) with hμ
  have hpi : Integrable (fun t => p t i) μ := by
    refine Integrable.of_bound (C := 1) (hpm i).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hp t i).1, (hp t i).2]
  have hpay : ∫ t, x t i ∂μ = ∫ s in a i..b i, interimPayment μ x i s * f i s := by
    rw [integral_eq_integral_integral_update' (valueLaw f a b) i (hx i)]
    exact integral_valueLaw_eq_intervalIntegral f a b i (hab i) (hfpos i) (hfc i) _
  have halloc : ∫ t, p t i ∂μ = ∫ s in a i..b i, interimAlloc μ p i s * f i s := by
    rw [integral_eq_integral_integral_update' (valueLaw f a b) i hpi]
    exact integral_valueLaw_eq_intervalIntegral f a b i (hab i) (hfpos i) (hfc i) _
  rw [hpay, halloc]
  exact integral_payment_mul_density_le_of_concave (hab i) (hfc i) (hfpos i) (hf1 i) (hIC i)
    (fun s _ => interimAlloc_mem_Icc (valueLaw f a b) hpm hp i s) (hIR i) (hR i) (hR0 i)
    (hRv i)

/-- **Revenue is at most the sum of revenue curves at the ex ante sale probabilities.** For
independent bidders with continuous positive densities on compact intervals, every mechanism
whose interim rules are Bayesian incentive compatible, with measurable allocations in `[0, 1]`,
integrable payments and nonnegative lowest-type interim utilities, earns
`E[∑ i, x i] ≤ ∑ i, R i (E[p i])` for any concave curves `R i` on `[0, 1]` with `R i 0 ≥ 0`
lying above every posted-price point `(S v, v S v)` of bidder `i`.
Joint payment integrability is enough for the inequality on the Bochner interim rules. Reading
all report-specific payments as expectations also requires integrability at every legal report. -/
theorem integral_sum_payment_le_sum (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i))
    {R : ι → ℝ → ℝ} (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) (hR0 : ∀ i, 0 ≤ R i 0)
    (hRv : ∀ i, ∀ v ∈ Icc (a i) (b i),
      v * survival (f i) (a i) v ≤ R i (survival (f i) (a i) v)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      ∑ i, R i (∫ t, p t i ∂(Measure.pi (valueLaw f a b))) := by
  rw [integral_finsetSum _ fun i _ => hx i]
  exact Finset.sum_le_sum fun i _ =>
    integral_payment_le_revenueBound f a b hab hfc hfpos hf1 hpm hp hx hIC hIR hR hR0 hRv i

omit [DecidableEq ι] in
/-- **Ex ante sale probabilities of a feasible mechanism are ex ante feasible.** -/
theorem isExAnteFeasible_integral_alloc (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    {p : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1) :
    IsExAnteFeasible fun i => ∫ t, p t i ∂μ := by
  have hpi : ∀ i, Integrable (fun t => p t i) μ := fun i => by
    refine Integrable.of_bound (C := 1) (hpm i).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hp t i).1, (hp t i).2]
  refine ⟨fun i => integral_nonneg fun t => (hp t i).1, ?_⟩
  rw [← integral_finsetSum _ fun i _ => hpi i]
  calc ∫ t, ∑ i, p t i ∂μ ≤ ∫ _t, (1 : ℝ) ∂μ :=
        integral_mono (integrable_finsetSum _ fun i _ => hpi i) (integrable_const 1) hfeas
    _ = 1 := by simp

/-- **Optimal revenue is at most the ex ante relaxation.** Under the hypotheses of
`integral_sum_payment_le_sum`, an ex post feasible mechanism (`∑ i, p t i ≤ 1` at every
profile) earns at most the ex ante revenue of the curves `R`, provided the ex ante program of
`R` is bounded above (as it is when each `R i` is bounded on `[0, 1]`).
Joint payment integrability is enough for the inequality on the Bochner interim rules. Reading
all report-specific payments as expectations also requires integrability at every legal report. -/
theorem integral_sum_payment_le_exAnteRevenue (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i))
    {R : ι → ℝ → ℝ} (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) (hR0 : ∀ i, 0 ≤ R i 0)
    (hRv : ∀ i, ∀ v ∈ Icc (a i) (b i),
      v * survival (f i) (a i) v ≤ R i (survival (f i) (a i) v))
    (hbdd : BddAbove (exAnteValues R)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤ exAnteRevenue R := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  exact (integral_sum_payment_le_sum f a b hab hfc hfpos hf1 hpm hp hx hIC hIR hR hR0 hRv).trans
    (sum_le_exAnteRevenue hbdd (isExAnteFeasible_integral_alloc _ hpm hp hfeas))

/-- **Regular bidders: optimal revenue is at most the ex ante relaxation of the revenue
curves.** If every `R i` is a revenue curve of `f i` (`IsDensityRevenueCurve`) and concave on
`[0, 1]` (regularity), and the ex ante program is bounded above, every ex post feasible,
Bayesian incentive-compatible, interim individually rational mechanism earns at most
`exAnteRevenue R` (Alaei et al. 2019, §2).
Joint payment integrability is enough for the inequality on the Bochner interim rules. Reading
all report-specific payments as expectations also requires integrability at every legal report. -/
theorem integral_sum_payment_le_exAnteRevenue_of_regular (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i))
    {R : ι → ℝ → ℝ} (hRc : ∀ i, IsDensityRevenueCurve (f i) (a i) (b i) (R i))
    (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) (hbdd : BddAbove (exAnteValues R)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤ exAnteRevenue R :=
  integral_sum_payment_le_exAnteRevenue f a b hab hfc hfpos hf1 hpm hp hfeas hx hIC hIR hR
    (fun i => ((hRc i).apply_zero (hab i) (hf1 i)).ge) (fun i v hv => (hRc i v hv).ge) hbdd

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
