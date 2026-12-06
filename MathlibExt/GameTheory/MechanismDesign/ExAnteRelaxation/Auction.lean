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

If the mechanism is Bayesian incentive compatible among reports in `[a i, b i]` and interim
individually rational for the lowest type `a i` of every bidder, then its expected revenue is at
most `∑ i, R i (q i)`, where `q i = E[p i]` is bidder `i`'s ex ante sale probability and `R i`
is any concave majorant of bidder `i`'s posted-price revenues with `R i 0 ≥ 0`
(`integral_sum_payment_le_sum`). This bound does not use ex post feasibility. If the allocation
is also ex post feasible, its ex ante sale probabilities are ex ante feasible, `∑ i, q i ≤ 1`
(`isExAnteFeasible_integral_alloc`), so the revenue is at most the ex ante relaxation
(`integral_sum_payment_le_exAnteRevenue`). Without ex post feasibility they need not be: giving
every bidder the item for free is incentive compatible and individually rational, with
`q i = 1` for every `i`. The constraint concerns ex ante probabilities, not interim ones: for
two uniform bidders and the highest-value allocation, the interim sale probabilities at own
reports `3/4` sum to `3/2`. For regular bidders `R i` is the revenue curve
(`integral_sum_payment_le_exAnteRevenue_of_regular`). Source: Alaei, Hartline, Niazadeh,
Pountourakis and Yuan, *Optimal auctions vs. anonymous pricing*, arXiv:1507.02615v1, §2: "The
revenue of the ex ante relaxation, which allocates to one agent in expectation, gives an upper
bound on the revenue of the optimal auction" (journal version: *Games Econ. Behav.* 118
(2019)).

The proof relaxes exactly one constraint: ex post feasibility is used only through
`∑ i, q i ≤ 1`. Each bidder's revenue is bounded by the single-agent theorem
`integral_payment_mul_density_le_of_concave` applied to its interim rules, and the interim
rules are averages over the product law (`integral_eq_integral_integral_update`).

Scope: independent values with continuous positive densities on compact intervals (no atoms,
bounded support); every theorem integrates against the product of the value laws. For
correlated values the bound can fail: the test module gives values `U` and `1 - U` with
uniform marginals and a mechanism earning `3/4`, above the bound `1/2` of the uniform curves.
The relaxation is a bound, not a mechanism: in the two-uniform client of the test module the
bound is `1/2`, attained by the ex ante point `(1/2, 1/2)`; posting the price `1/2` to each
bidder separately realizes that point, and both offers are then accepted with probability
`1/4`, which would sell two items. The vector `q` alone does not determine the joint sale
event.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The marginalized slice is integrable.** Under a finite product of probability measures
`ν j` on `ℝ`, for an integrable profile function `g` the function
`s ↦ ∫ g (update t i s) d(∏ ν)` is integrable against the `i`-th law. -/
theorem integrable_integral_update (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (i : ι) {g : (ι → ℝ) → ℝ} (hg : Integrable g (Measure.pi ν)) :
    Integrable (fun s => ∫ t, g (Function.update t i s) ∂(Measure.pi ν)) (ν i) :=
  ((measurePreserving_update_pi ν i).integrable_comp_of_integrable hg).integral_prod_right

omit [Fintype ι] [DecidableEq ι] in
/-- **Integration against the value law is the interval integral against the weight.** For
ordered endpoints `a i < b i` and a weight `f i` that is continuous and positive on
`[a i, b i]`, `∫ h d(valueLaw f a b i) = ∫_{a i}^{b i} h * f i` for every `h`; `f i` need not
integrate to `1`. The sign hypothesis is needed because `valueLaw` clips negative weights: for
`f i = -1` and `h = 1` on `[0, 1]` the two sides are `0` and `-1`. -/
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
    rw [integral_eq_integral_integral_update (valueLaw f a b) i (hx i)]
    exact integral_valueLaw_eq_intervalIntegral f a b i (hab i) (hfpos i) (hfc i) _
  have halloc : ∫ t, p t i ∂μ = ∫ s in a i..b i, interimAlloc μ p i s * f i s := by
    rw [integral_eq_integral_integral_update (valueLaw f a b) i hpi]
    exact integral_valueLaw_eq_intervalIntegral f a b i (hab i) (hfpos i) (hfc i) _
  rw [hpay, halloc]
  exact integral_payment_mul_density_le_of_concave (hab i) (hfc i) (hfpos i) (hf1 i) (hIC i)
    (fun s _ => interimAlloc_mem_Icc (valueLaw f a b) hpm hp i s) (hIR i) (hR i) (hR0 i)
    (hRv i)

/-- **Revenue is at most the sum of revenue curves at the ex ante sale probabilities.** For
independent bidders (the profile law is the product of the value laws) whose values have
continuous positive probability densities `f i` on compact intervals `[a i, b i]`, every
mechanism whose interim rules are Bayesian incentive compatible among reports in `[a i, b i]`,
with measurable allocations in `[0, 1]`, integrable payments and nonnegative lowest-type interim
utilities, earns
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
/-- **Ex ante sale probabilities of a feasible mechanism are ex ante feasible.** If a
measurable allocation with values in `[0, 1]` is ex post feasible (`∑ i, p t i ≤ 1` at every
profile), its ex ante sale probabilities `∫ p i dμ` under a probability law `μ` sum to at most
`1`. -/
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
curves.** For independent bidders (the profile law is the product of the value laws) whose
values have continuous positive probability densities `f i` on compact intervals
`[a i, b i]`: if every `R i` is a revenue curve of `f i` (`IsDensityRevenueCurve`) and concave
on `[0, 1]` (regularity), and the ex ante program is bounded above, every ex post feasible
mechanism with measurable allocations in `[0, 1]` and integrable payments that is Bayesian
incentive compatible among reports in `[a i, b i]` and interim individually rational at each
lowest type `a i` earns at most `exAnteRevenue R` (Alaei et al., arXiv:1507.02615v1, §2). The
independence is needed: for values `U` and `1 - U` with `U` uniform on `[0, 1]`, whose
marginals are uniform, selling to the higher of two reports that sum to `1` at that report is
ex post individually rational and ex post incentive compatible on the support and earns `3/4`,
above the bound `1/2` of the uniform revenue curves.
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
