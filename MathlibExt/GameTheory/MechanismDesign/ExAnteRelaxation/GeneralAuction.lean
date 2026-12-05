/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralLaw
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Optimal revenue is at most the ex ante relaxation: general nonnegative laws

Finitely many bidders have independent values with arbitrary laws `ν i` on `[0, ∞)` (atoms,
unbounded support and gaps allowed, no finite mean assumed). A mechanism is a measurable
allocation rule `p` with values in `[0, 1]`, ex post feasible (`∑ i, p t i ≤ 1`), with
integrable payments `x`; its interim rules (`interimAlloc`, `interimPayment` of
`VirtualWelfare`, against `Measure.pi ν`) are incentive compatible on the type space `[0, ∞)`
and give each zero type a nonnegative utility. Then

`E[∑ i, x i] ≤ ∑ i, R i (E[p i]) ≤ exAnteRevenue R`

for any curves `R i`, concave on `[0, 1]`, lying above bidder `i`'s feasible posted prices
(`integral_sum_payment_le_exAnteRevenue_general`). The raw revenue curve
`q ↦ q sup {v | q ≤ ν.real [v, ∞)}` lies above them (`raw_revenueCurve_majorizes`), so for a
regular bidder, whose raw curve is concave, the raw curve itself can be used.

## Hypothesis on incentive compatibility

Incentive compatibility is required for every type in `[0, ∞)`, the declared type space, not
only on the support of `ν i`; a mechanism defined only on the support must first be extended.
The IC and IR hypotheses use Bochner interim rules for every legal report. Joint integrability
ensures integrable payment slices almost everywhere, not at an arbitrary fixed report; at a
nonintegrable slice the Bochner integral is zero. The usual interpretation as an expected
payment at *every* report requires slice integrability for all nonnegative reports.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-- **The raw revenue curve majorizes feasible posted prices.** For a probability law `μ` and
`R q = q sup {v | q ≤ μ.real [v, ∞)}`: if the price `c` is accepted with probability at least
`q`, then `c q ≤ R q`. -/
theorem raw_revenueCurve_majorizes (μ : Measure ℝ) [IsProbabilityMeasure μ] {c q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hcq : q ≤ μ.real (Ici c)) :
    c * q ≤ q * sSup {v | q ≤ μ.real (Ici v)} := by
  rcases eq_or_lt_of_le hq.1 with hq0 | hq0
  · rw [← hq0]; simp
  -- the set of prices accepted with probability at least `q > 0` is bounded above
  have hbdd : BddAbove {v | q ≤ μ.real (Ici v)} := by
    have ht := ProbabilityTheory.tendsto_cdf_atTop μ
    obtain ⟨V, hV⟩ := (ht.eventually (lt_mem_nhds (show 1 - q < 1 by linarith))).exists
    refine ⟨V + 1, fun v hv => ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : Ici v ⊆ (Iic V)ᶜ := fun t ht => by
      simp only [mem_compl_iff, mem_Iic, not_le]; linarith [mem_Ici.1 ht]
    have h1 : μ.real (Ici v) ≤ 1 - μ.real (Iic V) := by
      calc μ.real (Ici v) ≤ μ.real (Iic V)ᶜ := measureReal_mono hsub
        _ = 1 - μ.real (Iic V) := by rw [measureReal_compl measurableSet_Iic]; simp
    rw [← ProbabilityTheory.cdf_eq_real] at h1
    have hv' : q ≤ μ.real (Ici v) := hv
    linarith
  have := le_csSup hbdd (show c ∈ {v | q ≤ μ.real (Ici v)} from hcq)
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Per-bidder bound, general laws.**
The inequality uses the Bochner interim rules. At all legal reports these are ordinary expected
payments when their slices are integrable, which joint integrability alone does not imply. -/
theorem integral_payment_le_revenueBound_general (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0)
    {R : ι → ℝ → ℝ} (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i))
    (hRmaj : ∀ i c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ (ν i).real (Ici c) → c * q ≤ R i q)
    (i : ι) :
    ∫ t, x t i ∂(Measure.pi ν) ≤ R i (∫ t, p t i ∂(Measure.pi ν)) := by
  have hpi : Integrable (fun t => p t i) (Measure.pi ν) := by
    refine Integrable.of_bound (C := 1) (hpm i).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hp t i).1, (hp t i).2]
  rw [SingleParameter.integral_eq_integral_integral_update ν i (hx i),
    SingleParameter.integral_eq_integral_integral_update ν i hpi]
  exact integral_payment_le_of_concave_general (h0 i) (hIC i)
    (fun s _ => interimAlloc_mem_Icc ν hpm hp i s) (hIR i)
    (integrable_integral_update ν i (hx i)) (hR i) (hRmaj i)

/-- **Optimal revenue is at most the ex ante relaxation, general nonnegative laws.**
The inequality uses the Bochner interim rules. At all legal reports these are ordinary expected
payments when their slices are integrable, which joint integrability alone does not imply. -/
theorem integral_sum_payment_le_exAnteRevenue_general (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0)
    {R : ι → ℝ → ℝ} (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i))
    (hRmaj : ∀ i c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ (ν i).real (Ici c) → c * q ≤ R i q)
    (hbdd : BddAbove (exAnteValues R)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ exAnteRevenue R := by
  rw [integral_finsetSum _ fun i _ => hx i]
  refine (Finset.sum_le_sum fun i _ =>
    integral_payment_le_revenueBound_general ν h0 hpm hp hx hIC hIR hR hRmaj i).trans ?_
  exact sum_le_exAnteRevenue hbdd (isExAnteFeasible_integral_alloc _ hpm hp hfeas)

/-- **Regular bidders with their raw revenue curves.** If each raw revenue curve
`q ↦ q sup {v | q ≤ (ν i).real [v, ∞)}` is concave on `[0, 1]` and the ex ante program of these
curves is bounded above, every mechanism as above earns at most their ex ante revenue.
The inequality uses the Bochner interim rules. At all legal reports these are ordinary expected
payments when their slices are integrable, which joint integrability alone does not imply. -/
theorem integral_sum_payment_le_exAnteRevenue_raw (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0)
    (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) fun q => q * sSup {v | q ≤ (ν i).real (Ici v)})
    (hbdd : BddAbove (exAnteValues fun i q => q * sSup {v | q ≤ (ν i).real (Ici v)})) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      exAnteRevenue fun i q => q * sSup {v | q ≤ (ν i).real (Ici v)} :=
  integral_sum_payment_le_exAnteRevenue_general ν h0 hpm hp hfeas hx hIC hIR hR
    (fun i _ _ _ hq hcq => raw_revenueCurve_majorizes (ν i) hq hcq) hbdd

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
