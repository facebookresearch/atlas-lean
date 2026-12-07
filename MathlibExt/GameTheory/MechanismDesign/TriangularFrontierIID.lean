/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierSubset
public import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Compact i.i.d. regular densities: carrier optimum, density optimum and anonymous reserve

Throughout, `n` buyers have independent values with one common law.

- **Marginal laws.** The family `iidLaw n g H : Fin n → Measure ℝ` has every member equal to the
  law with density `g` on `[0, H]`; `iidLawIcc n g a b` is the same on `[a, b]`.
- **Joint law.** The profile has joint law `Measure.pi` of that family.
- **Density hypotheses**, wherever they are used:
  - `0 ≤ a < b` (on `[0, H]`, simply `0 < H`);
  - `g` continuous on `[a, b]` and positive at every point of `[a, b]`, endpoints included;
  - `∫_a^b g = 1`;
  - a nondecreasing virtual value `virtualValue g a b` on `[a, b]`, where stated.

## The carrier upper bound on `[a, b]`

`integral_sum_pay_le_optimalIcc_of_supportAdmissible` assumes the density hypotheses and a
nondecreasing virtual value. It bounds every mechanism that is `IsSupportAdmissible` on some
carriers `S i` by the expected revenue of the virtual-score auction on `[a, b]`.

The carriers are only required to have full measure (`(S i)ᶜ` is null); they need not contain `a`
or `b`. Incentive compatibility is for true types and reports in `S i`, interim IR holds on `S i`,
and only the joint integrability of payments is used, through Fubini.

The proof goes in three steps:
- **Envelope.** Each interim menu on `S i` is replaced by its envelope
  (`ExAnteRelaxation.SupportEnvelope`). The envelope is incentive compatible on all of `[a, b]` and
  equals the interim rules on `S i`, hence almost surely.
- **Lowest type.** The envelope's utility at `a` is the menu utility, which is `≥ 0` whether or
  not `a ∈ S i`.
- **Myerson's identity on `[a, b]`** (`integral_payment_mul_density`) subtracts that lowest-type
  utility. Each expected payment is therefore at most its expected virtual surplus, and that is
at most the
  virtual-score auction's surplus almost surely.

The class `IsFeasibleBICIRIcc` uses a different domain: incentive compatibility, interim IR and
payment slices are all on `[a, b]` itself. `isSupportAdmissible_of_isFeasibleBICIRIcc` maps it into
the carrier class.

## Ties at a reserve

`sum_reservePay_eq_reserveReceipt_of_ne` is pointwise. Off the profiles where some value equals
`r`, and for nonnegative values, two rules pay the same:
- the strict-reserve auction of `SingleItemReserveAuction`, where a value equal to `r` does not
  sell;
- the ties-buy receipt `reserveReceipt r`.

Under a density those profiles are null (`ae_forall_mem_Icc_ne`). So for every `r ≥ 0` the
ties-buy revenue `anonymousReserveRevenue` is `ofReal` of the strict auction's signed expected
revenue (`anonymousReserveRevenue_eq_ofReal_reservePay_Icc`). This uses the density: with atoms the
two can differ (see the tests). Ties in the virtual value, on a plateau of positive mass, need not
be null.

## The case `[0, H]`

`iidOptimalRevenue n g H hg1` is defined as the integral of the total payment of Myerson's
virtual-score
auction `optimalPay` for the density `g` on `[0, H]`. The integral is defined given `∫₀ᴴ g = 1`;
it is the
optimum only under the hypotheses above with a nondecreasing virtual value. With `0 < H`, those
density hypotheses and a nondecreasing virtual value:

- `optimalSupportRevenue_iidLaw_eq`: the carrier optimum `optimalSupportRevenue` of
  `TriangularFrontierSubset` equals `iidOptimalRevenue`. The upper bound is the `a = 0` case of the
  carrier bound above, through `optimalPayIcc_zero`.
- `anonymousReserveBenchmark_eq_ofReal_iidOptimal` (`n ≥ 1`): the anonymous-reserve benchmark is
  `ofReal` of it. The proof uses `SingleItemReserveAuction.exists_reserve` and
  `integral_sum_reservePay_eq_optimal` together with the tie bridge.
- `iidOptimalRevenue_pos` (`n ≥ 1`): it is positive. This gives the ratio
  `iid_regular_density_optimalSupportRevenue_div_ar_eq_one`.

This module proves the general carrier upper bound and the reserve-tie comparison on `[a, b]`.
Its optimal reserve and ratio statement here specializes to `[0, H]`.

Laws with atoms, unbounded support, or a density vanishing at an endpoint are not covered, and no
attainment claim is made for them.

## Sources

The revenue identity and the virtual-score optimal auction are Myerson's (*Math. Oper. Res.* 6(1)
(1981), §§3–5), formalized in `VirtualValuation` and `SingleItemOptimalAuction`. Several
statements here are this library's bridges and are not quoted from a source: the carrier
formulation (`IsSupportAdmissible`, `optimalSupportRevenue`), the envelope extension, and the
identification of the strict and ties-buy reserve rules under a density.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

variable {n : ℕ} [Nonempty (Fin n)] {g : ℝ → ℝ} {H : ℝ}

/-- The family of `n` marginal measures on `ℝ`, each given by weighting Lebesgue measure on `[0,
H]` with `ENNReal.ofReal (g t)`. -/
noncomputable abbrev iidLaw (n : ℕ) (g : ℝ → ℝ) (H : ℝ) : Fin n → Measure ℝ :=
  valueLaw (fun _ : Fin n => g) (fun _ => 0) (fun _ => H)

/-- The family of `n` marginal measures on `ℝ`, each given by weighting Lebesgue measure on `[a,
b]` with `ENNReal.ofReal (g t)`. -/
noncomputable abbrev iidLawIcc (n : ℕ) (g : ℝ → ℝ) (a b : ℝ) : Fin n → Measure ℝ :=
  valueLaw (fun _ : Fin n => g) (fun _ => a) (fun _ => b)

/-- At lower endpoint `0`, the family `iidLawIcc n g 0 H` is definitionally `iidLaw n g H`.
This equality of marginal measures does not require positivity or normalization of `g`. -/
theorem iidLawIcc_zero (n : ℕ) (g : ℝ → ℝ) (H : ℝ) : iidLawIcc n g 0 H = iidLaw n g H := rfl

/-- Given `hg1 : ∫ t in (0 : ℝ)..H, g t = 1`, the integral `∫ t, ∑ i, optimalPay (fun _ => g)
(fun _ => H) (fun _ => hg1) t i ∂Measure.pi (iidLaw n g H)`. -/
noncomputable def iidOptimalRevenue (n : ℕ) (g : ℝ → ℝ) (H : ℝ)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1) : ℝ :=
  ∫ t, ∑ i, optimalPay (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) t i
    ∂Measure.pi (iidLaw n g H)

/-! ### Support facts and the carrier bound on `[a, b]` -/

section Icc

variable {a b : ℝ}

omit [Nonempty (Fin n)] in
private theorem isProbabilityMeasure_iidLawIcc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hgpos : ∀ t ∈ Icc a b, 0 < g t) (hg1 : ∫ t in a..b, g t = 1) (i : Fin n) :
    IsProbabilityMeasure (iidLawIcc n g a b i) :=
  isProbabilityMeasure_valueLaw hab hgc hgpos hg1

omit [Nonempty (Fin n)] in
/-- For `a < b` and `g` continuous and positive on `[a, b]` with `∫_a^b g = 1`: under the joint law,
almost surely every value lies in `[a, b]` and no value equals the fixed `r`. -/
theorem ae_forall_mem_Icc_ne (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hgpos : ∀ t ∈ Icc a b, 0 < g t) (hg1 : ∫ t in a..b, g t = 1) (r : ℝ) :
    ∀ᵐ t ∂Measure.pi (iidLawIcc n g a b), ∀ i : Fin n, t i ∈ Icc a b ∧ t i ≠ r := by
  have := isProbabilityMeasure_iidLawIcc (n := n) hab hgc hgpos hg1
  rw [ae_all_iff]
  intro i
  have h0 : iidLawIcc n g a b i ((Icc a b)ᶜ ∪ {r}) = 0 := by
    unfold iidLawIcc valueLaw
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply ((measurableSet_Icc.compl).union (measurableSet_singleton r))]
    refine measure_mono_null (t := {r}) (fun x hx => ?_) Real.volume_singleton
    rcases hx with ⟨hx1 | hx1, hx2⟩
    · exact absurd hx2 hx1
    · exact hx1
  have hmp := measurePreserving_eval (iidLawIcc n g a b) i
  have hmem : ∀ᵐ x ∂(iidLawIcc n g a b i), x ∈ Icc a b ∧ x ≠ r := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_ofPred_eq, not_and_or, not_not] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
  rw [← hmp.map_eq] at hmem
  exact (ae_map_iff hmp.measurable.aemeasurable
    (measurableSet_Icc.inter (measurableSet_singleton r).compl)).mp hmem

omit [Nonempty (Fin n)] in
/-- Every `IsFeasibleBICIRIcc` mechanism on `[a, b]` (incentive compatibility, interim IR and
payment slices on `[a, b]`) is `IsSupportAdmissible` on the carriers `S i = [a, b]`, which have full
measure. -/
theorem isSupportAdmissible_of_isFeasibleBICIRIcc {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsFeasibleBICIRIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) p x) :
    IsSupportAdmissible (iidLawIcc n g a b) (fun _ => Icc a b) p x := by
  refine ⟨fun _ => ?_, hadm.measurable_alloc,
    fun t i => (hadm.alloc_mem t).1 i,
    fun t => (hadm.alloc_mem t).2, hadm.integrable_pay, hadm.integrable_pay_update,
    hadm.bic, hadm.interimIR⟩
  unfold iidLawIcc valueLaw
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

omit [Nonempty (Fin n)] in
/-- For `a < b` and `g` continuous and positive on `[a, b]` with `∫_a^b g = 1`, and a measurable
allocation coordinate `q` with values in `[0, 1]`: the virtual surplus `φ(t i) · q t i` is
integrable under the joint law. On the support, `φ` is the bounded measurable score `scoreIcc`. -/
theorem integrable_virtualValue_mul_Icc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hgpos : ∀ t ∈ Icc a b, 0 < g t) (hg1 : ∫ t in a..b, g t = 1)
    {q : (Fin n → ℝ) → Fin n → ℝ} (hqm : ∀ i, Measurable fun t => q t i)
    (hq : ∀ t i, q t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    Integrable (fun t => virtualValue g a b hg1 (t i) * q t i)
      (Measure.pi (iidLawIcc n g a b)) := by
  have := isProbabilityMeasure_iidLawIcc (n := n) hab hgc hgpos hg1
  obtain ⟨C, hC⟩ := exists_abs_scoreIcc_le (f := fun _ : Fin n => g) (a := fun _ => a)
    (b := fun _ => b) (hf1 := fun _ => hg1) (fun _ => hab) (fun _ => hgc) (fun _ => hgpos) i
  have hm := measurable_scoreIcc (f := fun _ : Fin n => g) (a := fun _ => a) (b := fun _ => b)
    (hf1 := fun _ => hg1) (fun _ => hab) (fun _ => hgc) (fun _ => hgpos) i
  have hqi : Integrable (fun t => q t i) (Measure.pi (iidLawIcc n g a b)) :=
    Integrable.of_bound (hqm i).aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hq t i).1, (hq t i).2])
  have hint := Integrable.bdd_mul hqi ((hm.comp (measurable_pi_apply i)).aestronglyMeasurable)
    (c := C) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hC _)
  refine hint.congr ?_
  filter_upwards [ae_forall_mem_Icc_ne (n := n) hab hgc hgpos hg1 0] with t ht
  simp only [Function.comp_apply]
  rw [scoreIcc_of_mem (f := fun _ : Fin n => g) (a := fun _ => a) (b := fun _ => b)
    (hf1 := fun _ => hg1) i (ht i).1]

omit [Nonempty (Fin n)] in
/-- **Upper bound over arbitrary carriers on `[a, b]`.** Assume `0 ≤ a < b`, `g` continuous on
`[a, b]` and positive at every point of `[a, b]`, `∫_a^b g = 1`, and a nondecreasing virtual value
on `[a, b]`. Let `S i` be any sets of full measure for bidder `i`'s law; they need not contain `a`
or `b`. Let `(p, x)` be `IsSupportAdmissible` on them: incentive constraints for true types and
reports in `S i`, and interim IR on `S i`. Then the expected total payment is at most that of the
virtual-score auction `optimalPayIcc` on `[a, b]`.

For each bidder the interim menu on `S i` is extended to the whole line by its envelope
(`SupportEnvelope`). The extension is incentive compatible on `[a, b]` and agrees with the interim
rules on `S i`, hence almost surely. Its utility at the lowest type `a` is the menu utility, `≥ 0`
whether or not `a ∈ S i`. Myerson's identity on `[a, b]` (`integral_payment_mul_density`, which
subtracts that utility) then bounds each bidder's expected payment by its expected virtual surplus.
Only the joint integrability of payments is used, through Fubini; the report-slice condition of the
class is not needed. -/
theorem integral_sum_pay_le_optimalIcc_of_supportAdmissible (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b))
    {S : Fin n → Set ℝ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsSupportAdmissible (iidLawIcc n g a b) S p x) :
    ∫ t, ∑ i, x t i ∂Measure.pi (iidLawIcc n g a b) ≤
      ∫ t, ∑ i, optimalPayIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (fun _ => hg1) t i
        ∂Measure.pi (iidLawIcc n g a b) := by
  have hS := hadm.carrier
  have hpm := hadm.measurable_alloc
  have hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1 := fun t i =>
    ⟨hadm.alloc_nonneg t i, (Finset.single_le_sum (fun j _ => hadm.alloc_nonneg t j)
      (Finset.mem_univ i)).trans (hadm.alloc_sum_le_one t)⟩
  have hfeas := hadm.alloc_sum_le_one
  have hx := hadm.integrable_pay
  have hIC := hadm.bic_support
  have hIR := hadm.ir_support
  have := isProbabilityMeasure_iidLawIcc (n := n) hab hgc hgpos hg1
  set μ := Measure.pi (iidLawIcc n g a b) with hμ
  have hφ_int : ∀ i, Integrable (fun t => virtualValue g a b hg1 (t i) * p t i) μ :=
    integrable_virtualValue_mul_Icc hab hgc hgpos hg1 hpm hp
  have hper : ∀ i : Fin n, ∫ t, x t i ∂μ ≤ ∫ t, virtualValue g a b hg1 (t i) * p t i ∂μ := by
    intro i
    set Q := interimAlloc μ p i
    set P := interimPayment μ x i
    have hQ01 : ∀ s ∈ S i, Q s ∈ Icc (0 : ℝ) 1 := fun s _ =>
      interimAlloc_mem_Icc (iidLawIcc n g a b) hpm hp i s
    set Qt := envelopeAlloc (S i) Q P
    set Pt := envelopePay (S i) Q P
    have hae : ∀ᵐ s ∂(iidLawIcc n g a b i), s ∈ S i := ae_iff.2 (hS i)
    have hPe : Pt =ᵐ[iidLawIcc n g a b i] P := hae.mono fun s hs =>
      envelopePay_of_mem (hIC i) hQ01 (hIR i) hs
    have hQe : Qt =ᵐ[iidLawIcc n g a b i] Q := hae.mono fun s hs => envelopeAlloc_of_mem hs
    have hpay : ∫ t, x t i ∂μ = ∫ s in a..b, Pt s * g s := by
      rw [integral_eq_integral_integral_update (iidLawIcc n g a b) i (hx i)]
      change (∫ s, P s ∂iidLawIcc n g a b i) = _
      rw [← integral_congr_ae hPe,
        integral_valueLaw_eq_intervalIntegral (fun _ : Fin n => g) (fun _ => a) (fun _ => b)
          i hab hgpos hgc Pt]
    have hICt : IsIncentiveCompatibleOn Qt Pt a b :=
      isIncentiveCompatibleOn_envelope (hIC i) hQ01 (hIR i) a b
    have hUt : 0 ≤ truthfulUtility Qt Pt a := by
      rw [truthfulUtility_envelope]
      exact menuUtility_nonneg (hIC i) hQ01 a
    have hmyerson := integral_payment_mul_density hab hgc hgpos hg1 hICt
    have hvirt : ∫ s in a..b, virtualValue g a b hg1 s * Qt s * g s =
        ∫ t, virtualValue g a b hg1 (t i) * p t i ∂μ := by
      have hbridge := integral_valueLaw_eq_intervalIntegral (fun _ : Fin n => g) (fun _ => a)
        (fun _ => b) i hab hgpos hgc (fun s => virtualValue g a b hg1 s * Qt s)
      rw [← hbridge]
      have hcong : (∫ s, virtualValue g a b hg1 s * Qt s ∂iidLawIcc n g a b i) =
          ∫ s, virtualValue g a b hg1 s * Q s ∂iidLawIcc n g a b i :=
        integral_congr_ae (hQe.mono fun s hs => by simp only [hs])
      rw [hcong]
      have hmarg := integral_eq_integral_integral_update (iidLawIcc n g a b) i (hφ_int i)
      rw [hmarg]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      have hred : (fun t => virtualValue g a b hg1 (Function.update t i s i) *
          p (Function.update t i s) i) =
          fun t => virtualValue g a b hg1 s * p (Function.update t i s) i := by
        funext t; rw [Function.update_self]
      change virtualValue g a b hg1 s * (∫ t, p (Function.update t i s) i ∂μ) = _
      dsimp only
      rw [hred, integral_const_mul]
    linarith
  have hsum : ∫ t, ∑ i, x t i ∂μ ≤ ∫ t, ∑ i, virtualValue g a b hg1 (t i) * p t i ∂μ := by
    rw [integral_finsetSum _ fun i _ => hx i, integral_finsetSum _ fun i _ => hφ_int i]
    exact Finset.sum_le_sum fun i _ => hper i
  have hopt := isFeasibleBICIRIcc_optimalIcc (n := n) (f := fun _ => g) (a := fun _ => a)
    (b := fun _ => b) (hf1 := fun _ => hg1) (fun _ => ha) (fun _ => hab) (fun _ => hgc)
    (fun _ => hgpos) (fun _ => hreg)
  have hopt_int : Integrable (fun t => ∑ i, virtualValue g a b hg1 (t i) *
      optimalAllocIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (fun _ => hg1) t i) μ :=
    integrable_finsetSum _ fun i _ => integrable_virtualValue_mul_Icc hab hgc hgpos hg1
      hopt.measurable_alloc (fun t i => mem_Icc_of_mem_feasibleSet (hopt.alloc_mem t) i) i
  have hvs_le : ∫ t, ∑ i, virtualValue g a b hg1 (t i) * p t i ∂μ ≤
      ∫ t, ∑ i, virtualValue g a b hg1 (t i) *
        optimalAllocIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (fun _ => hg1) t i ∂μ := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hφ_int i) hopt_int ?_
    filter_upwards [ae_forall_mem_Icc_ne (n := n) hab hgc hgpos hg1 0] with t ht
    exact sum_mul_le_sum_mul_optimalAllocIcc (f := fun _ : Fin n => g) (a := fun _ => a)
      (b := fun _ => b) (hf1 := fun _ => hg1) (fun i => (ht i).1)
      ⟨fun i => (hp t i).1, hfeas t⟩
  have hopt_eq := integral_sum_optimalPayIcc_eq (n := n) (f := fun _ => g) (a := fun _ => a)
    (b := fun _ => b) (hf1 := fun _ => hg1) (fun _ => ha) (fun _ => hab) (fun _ => hgc)
    (fun _ => hgpos) (fun _ => hreg)
  linarith

omit [Nonempty (Fin n)] in
/-- For `0 ≤ a < b`, `g` continuous on `[a, b]` and positive at every point of `[a, b]`,
`∫_a^b g = 1`: the strict-reserve auction `SingleItemReserveAuction` with any reserve `r` is in
`IsFeasibleBICIRIcc` on `[a, b]`. -/
theorem isFeasibleBICIRIcc_reserve (ha : 0 ≤ a) (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hgpos : ∀ t ∈ Icc a b, 0 < g t) (hg1 : ∫ t in a..b, g t = 1) (r : ℝ) :
    IsFeasibleBICIRIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (reserveAlloc r)
      (reservePay r) :=
  isFeasibleBICIRIcc_scoreAuction (measurable_reserveScore r) (monotone_reserveScore r)
    (fun _ => ha) (fun _ => hab) (fun _ => hgc) (fun _ => hgpos) (fun _ => hg1)

/-- For `n ≥ 1` buyers, a nonnegative reserve `r`, and nonnegative bids none equal to `r`,
the sum of the strict-reserve auction's payments equals the inclusive `reserveReceipt r`.
This is pointwise; if a bid equals the reserve, the rules can disagree. -/
theorem sum_reservePay_eq_reserveReceipt_of_ne {r : ℝ} (hr : 0 ≤ r) {t : Fin n → ℝ}
    (ht0 : ∀ i, 0 ≤ t i) (hne : ∀ i, t i ≠ r) :
    ∑ i, SingleItemReserveAuction.reservePay r t i = SingleItemPricing.reserveReceipt r t := by
  have hpay : ∀ i, SingleItemReserveAuction.reservePay r t i =
      reservePrice r t i * SingleItemReserveAuction.reserveAlloc r t i :=
    fun i => reservePay_eq_reservePrice_mul hr t i (ht0 i)
  simp_rw [hpay]
  rw [reserveReceipt_eq]
  have hwin_iff : ∀ i, IsScoreWinner (fun j => reserveScore r j (t j)) i ↔
      r < t (vickreyWinner t) ∧ i = vickreyWinner t := by
    intro i
    unfold IsScoreWinner reserveScore
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hmax : ∀ j, t j ≤ t i := fun j => by linarith [h2 j]
      have hlt : ∀ j, j < i → t j < t i := fun j hj => by linarith [h3 j hj]
      have hwi : vickreyWinner t = i := by
        have hiS : i ∈ univ.filter (fun k => ∀ l, t l ≤ t k) :=
          mem_filter.2 ⟨mem_univ i, hmax⟩
        have hle : vickreyWinner t ≤ i := min'_le _ _ hiS
        rcases lt_or_eq_of_le hle with h | h
        · exact absurd (vickreyWinner_max t i) (not_le.2 (hlt _ h))
        · exact h
      exact ⟨by rw [hwi]; linarith, hwi.symm⟩
    · rintro ⟨h1, rfl⟩
      refine ⟨by linarith, fun j => by linarith [vickreyWinner_max t j], fun j hj => ?_⟩
      have hlt : t j < t (vickreyWinner t) := by
        by_contra hle
        push Not at hle
        have hjS : j ∈ univ.filter (fun k => ∀ l, t l ≤ t k) :=
          mem_filter.2 ⟨mem_univ j, fun l => (vickreyWinner_max t l).trans hle⟩
        exact absurd hj (not_lt.2 (min'_le _ _ hjS))
      linarith
  by_cases hgt : r < t (vickreyWinner t)
  · rw [ite_eq_left hgt.le]
    have hw : IsScoreWinner (fun j => reserveScore r j (t j)) (vickreyWinner t) :=
      (hwin_iff _).2 ⟨hgt, rfl⟩
    rw [Finset.sum_eq_single (vickreyWinner t)]
    · rw [SingleItemReserveAuction.reserveAlloc, scoreAlloc, scoreWinAlloc_of_isScoreWinner hw,
        mul_one]
      unfold reservePrice vickreyPrice
      split_ifs with hne_img
      · apply le_antisymm
        · refine (Finset.fold_max_le _).2 ⟨le_max_left _ _, fun j hj => ?_⟩
          exact (le_max' _ _ (mem_image.2 ⟨j, hj, rfl⟩)).trans (le_max_right _ _)
        · refine max_le ((Finset.le_fold_max _).2 (Or.inl le_rfl)) ?_
          refine max'_le _ _ _ fun y hy => ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
          exact (Finset.le_fold_max _).2 (Or.inr ⟨j, hj, le_rfl⟩)
      · have hempty : univ.erase (vickreyWinner t) = ∅ := by
          by_contra hne_er
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne_er
          exact hne_img ⟨t j, mem_image.2 ⟨j, hj, rfl⟩⟩
        rw [hempty, fold_empty, max_eq_left hr]
    · intro j _ hjw
      have hnw : ¬ IsScoreWinner (fun k => reserveScore r k (t k)) j :=
        fun h => hjw ((hwin_iff j).1 h).2
      rw [SingleItemReserveAuction.reserveAlloc, scoreAlloc,
        scoreWinAlloc_of_not_isScoreWinner hnw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlt : ¬ r ≤ t (vickreyWinner t) := fun hle =>
      hgt (lt_of_le_of_ne hle (hne (vickreyWinner t)).symm)
    rw [ite_eq_right hlt]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnw : ¬ IsScoreWinner (fun k => reserveScore r k (t k)) j :=
      fun h => hgt ((hwin_iff j).1 h).1
    rw [SingleItemReserveAuction.reserveAlloc, scoreAlloc,
      scoreWinAlloc_of_not_isScoreWinner hnw, mul_zero]

omit [Nonempty (Fin n)] in
/-- **Ties buy vs. strict reserve, under a density.** For `n ≥ 1`, `0 ≤ a < b`, `g` continuous on
`[a, b]` and positive at every point of `[a, b]`, `∫_a^b g = 1`, and every reserve `r ≥ 0`: the
ties-buy `anonymousReserveRevenue` is `ENNReal.ofReal` of the strict-reserve auction's signed
expected revenue. The two receipts agree off the null set where some value equals `r`. For point
masses this fails (see the tests). -/
theorem anonymousReserveRevenue_eq_ofReal_reservePay_Icc [Nonempty (Fin n)] (ha : 0 ≤ a)
    (hab : a < b) (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue (iidLawIcc n g a b) r =
      ENNReal.ofReal (∫ t, ∑ i, reservePay r t i ∂Measure.pi (iidLawIcc n g a b)) := by
  have := isProbabilityMeasure_iidLawIcc (n := n) hab hgc hgpos hg1
  have hae : (fun t => reserveReceipt r t) =ᵐ[Measure.pi (iidLawIcc n g a b)]
      fun t => ∑ i, reservePay r t i := by
    filter_upwards [ae_forall_mem_Icc_ne (n := n) hab hgc hgpos hg1 r] with t ht
    exact (sum_reservePay_eq_reserveReceipt_of_ne hr (fun i => ha.trans (ht i).1.1)
      (fun i => (ht i).2)).symm
  have hint : Integrable (fun t => ∑ i, reservePay r t i) (Measure.pi (iidLawIcc n g a b)) :=
    integrable_finsetSum _ fun i _ =>
      (isFeasibleBICIRIcc_reserve (n := n) ha hab hgc hgpos hg1 r).integrable_pay i
  have hnn : 0 ≤ᵐ[Measure.pi (iidLawIcc n g a b)] fun t => ∑ i, reservePay r t i := by
    filter_upwards [hae] with t ht
    rw [← ht]
    exact reserveReceipt_nonneg hr t
  unfold anonymousReserveRevenue
  rw [lintegral_congr_ae (hae.mono fun t ht => congrArg ENNReal.ofReal ht),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]

end Icc

/-! ### The case `[0, H]` -/

omit [Nonempty (Fin n)] in
/-- Every `IsFeasibleBICIR` mechanism on `[0, H]` is `IsSupportAdmissible` on `S i = [0, H]`. -/
theorem isSupportAdmissible_of_isFeasibleBICIR
    {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsFeasibleBICIR (fun _ : Fin n => g) (fun _ => H) p x) :
    IsSupportAdmissible (iidLaw n g H) (fun _ => Icc 0 H) p x :=
  isSupportAdmissible_of_isFeasibleBICIRIcc (a := 0) (b := H)
    (isFeasibleBICIR_iff_isFeasibleBICIRIcc.1 hadm)

omit [Nonempty (Fin n)] in
/-- **Upper bound over arbitrary carriers on `[0, H]`**: under `0 < H`, a continuous density
positive on `[0, H]` with mass one and a nondecreasing virtual value, every support-admissible
mechanism (full-measure carriers, incentive constraints and IR on the carriers) earns at most
`iidOptimalRevenue n g H hg1`. This is the case `a = 0` of
`integral_sum_pay_le_optimalIcc_of_supportAdmissible`, with `optimalPayIcc_zero`. -/
theorem integral_sum_pay_le_iidOptimal_of_supportAdmissible (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H))
    {S : Fin n → Set ℝ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsSupportAdmissible (iidLaw n g H) S p x) :
    ∫ t, ∑ i, x t i ∂Measure.pi (iidLaw n g H) ≤ iidOptimalRevenue n g H hg1 := by
  have h := integral_sum_pay_le_optimalIcc_of_supportAdmissible (a := 0) le_rfl hH hgc hgpos hg1
    hreg hadm
  rw [optimalPayIcc_zero (fun _ => hH) (fun _ => hgpos)] at h
  exact h

omit [Nonempty (Fin n)] in
/-- **Carrier optimum on `[0, H]`.** For `0 < H`, `g` continuous on `[0, H]` and positive at every
point of `[0, H]`, `∫_0^H g = 1`, and a nondecreasing virtual value on `[0, H]`:
`optimalSupportRevenue (iidLaw n g H) = iidOptimalRevenue n g H hg1`. The virtual-score auction is
in the carrier class, and every carrier mechanism earns at most its revenue. -/
theorem optimalSupportRevenue_iidLaw_eq (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    optimalSupportRevenue (iidLaw n g H) = iidOptimalRevenue n g H hg1 := by
  have hmem : iidOptimalRevenue n g H hg1 ∈ optimalSupportRevenueSet (iidLaw n g H) :=
    ⟨fun _ => Icc 0 H, optimalAlloc (fun _ => g) (fun _ => H) (fun _ => hg1),
      optimalPay (fun _ => g) (fun _ => H) (fun _ => hg1),
      isSupportAdmissible_of_isFeasibleBICIR
        (isFeasibleBICIR_optimal (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hreg)),
      rfl⟩
  have hbdd : BddAbove (optimalSupportRevenueSet (iidLaw n g H)) := by
    refine ⟨iidOptimalRevenue n g H hg1, ?_⟩
    rintro R ⟨S, p, x, hadm, rfl⟩
    exact integral_sum_pay_le_iidOptimal_of_supportAdmissible hH hgc hgpos hg1 hreg hadm
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun R ⟨S, p, x, hadm, hR⟩ =>
      hR ▸ integral_sum_pay_le_iidOptimal_of_supportAdmissible hH hgc hgpos hg1 hreg hadm)
    (le_csSup hbdd hmem)

/-- For `n ≥ 1` independent buyers with the same density on `[0, H]` (`0 < H`, with the density
continuous, positive on `[0, H]` and of mass one), the
ties-buy `anonymousReserveRevenue` at any `r ≥ 0` is `ENNReal.ofReal` of the expected revenue of the
strict-reserve auction `SingleItemReserveAuction.reservePay r`. This is the case `a = 0` of
`anonymousReserveRevenue_eq_ofReal_reservePay_Icc`. -/
theorem anonymousReserveRevenue_eq_ofReal_reservePay (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1) {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue (iidLaw n g H) r =
      ENNReal.ofReal (∫ t, ∑ i, SingleItemReserveAuction.reservePay r t i
        ∂Measure.pi (iidLaw n g H)) :=
  anonymousReserveRevenue_eq_ofReal_reservePay_Icc le_rfl hH hgc hgpos hg1 hr

/-- For `n ≥ 1`, `0 < H`, `g` continuous on `[0, H]` and positive at every point of `[0, H]`,
`∫_0^H g = 1`, and a nondecreasing virtual value on `[0, H]`: `iidOptimalRevenue n g H hg1 > 0`. -/
theorem iidOptimalRevenue_pos (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    0 < iidOptimalRevenue n g H hg1 := by
  have : ∀ i, IsProbabilityMeasure (iidLaw n g H i) := fun _ =>
    isProbabilityMeasure_valueLaw hH hgc hgpos hg1
  obtain ⟨r, hr, hneg, hpos⟩ := exists_reserve (hg1 := hg1) hH hgc hgpos hreg
  have heq := integral_sum_reservePay_eq_optimal (n := n) (hg1 := hg1) hH hgc hgpos hreg hneg hpos
  have hAP_pos : 0 < ∫ t, anonymousReceipt r t ∂Measure.pi (iidLaw n g H) := by
    rw [expectedAnonymousRevenue_eq]
    have hlt1 : (iidLaw n g H (Classical.arbitrary (Fin n))).real (Iio r) < 1 := by
      rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
      have htail : 0 < (iidLaw n g H (Classical.arbitrary (Fin n))).real (Ici r) := by
        unfold iidLaw valueLaw
        rw [measureReal_def, withDensity_apply _ measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici]
        have hset : Ici r ∩ Icc 0 H = Icc r H := by
          ext x; simp only [mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hr.1.le.trans h1, h2⟩⟩
        rw [hset]
        have hgcr : ContinuousOn g (Icc r H) := hgc.mono (Icc_subset_Icc_left hr.1.le)
        have hnn : 0 ≤ᵐ[volume.restrict (Icc r H)] g :=
          ae_restrict_of_forall_mem measurableSet_Icc fun x hx =>
            (hgpos x ⟨hr.1.le.trans hx.1, hx.2⟩).le
        rw [← ofReal_integral_eq_lintegral_ofReal hgcr.integrableOn_Icc hnn,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2.le]
        exact intervalIntegral.intervalIntegral_pos_of_pos_on
          (hgcr.intervalIntegrable_of_Icc hr.2.le)
          (fun x hx => hgpos x ⟨hr.1.le.trans hx.1.le, hx.2.le⟩) hr.2
      linarith
    have hprod_lt : ∏ i, (iidLaw n g H i).real (Iio r) < 1 := by
      let i₀ := Classical.arbitrary (Fin n)
      rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
      have hrest : ∏ j ∈ univ.erase i₀, (iidLaw n g H j).real (Iio r) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
      have hrest0 : 0 ≤ ∏ j ∈ univ.erase i₀, (iidLaw n g H j).real (Iio r) :=
        Finset.prod_nonneg fun _ _ => measureReal_nonneg
      have hi00 : 0 ≤ (iidLaw n g H i₀).real (Iio r) := measureReal_nonneg
      nlinarith
    exact mul_pos hr.1 (sub_pos.2 hprod_lt)
  have h1 : ENNReal.ofReal (∫ t, anonymousReceipt r t ∂Measure.pi (iidLaw n g H)) ≤
      ENNReal.ofReal (iidOptimalRevenue n g H hg1) := by
    rw [ofReal_integral_anonymousReceipt (iidLaw n g H) hr.1.le]
    have h2 : ENNReal.ofReal r * Measure.pi (iidLaw n g H) {b | r ≤ highestBid b} ≤
        anonymousReserveRevenue (iidLaw n g H) r := by
      rw [anonymousReserveRevenue_eq (iidLaw n g H) hr.1.le]
      exact le_self_add
    rw [anonymousReserveRevenue_eq_ofReal_reservePay hH hgc hgpos hg1 hr.1.le, heq] at h2
    exact h2
  have hpos' : (0 : ℝ≥0∞) < ENNReal.ofReal (iidOptimalRevenue n g H hg1) :=
    (ENNReal.ofReal_pos.2 hAP_pos).trans_le h1
  exact ENNReal.ofReal_pos.1 hpos'

/-- **`AR = OPT` on `[0, H]`.** For `n ≥ 1`, `0 < H`, `g` continuous on `[0, H]` and positive at
every point of `[0, H]`, `∫_0^H g = 1`, and a nondecreasing virtual value on `[0, H]`: the ties-buy
anonymous-reserve benchmark is `ENNReal.ofReal (iidOptimalRevenue n g H hg1)`. -/
theorem anonymousReserveBenchmark_eq_ofReal_iidOptimal (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    anonymousReserveBenchmark (iidLaw n g H) = ENNReal.ofReal (iidOptimalRevenue n g H hg1) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [anonymousReserveRevenue_eq_ofReal_reservePay hH hgc hgpos hg1 (mem_Ici.1 hr)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact integral_sum_pay_le_optimal (fun _ => hH) (fun _ => hgc) (fun _ => hgpos)
      (fun _ => hreg)
      (isFeasibleBICIR_scoreAuction (measurable_reserveScore r) (monotone_reserveScore r)
        (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hg1))
  · obtain ⟨r, hr, hneg, hpos⟩ := exists_reserve (hg1 := hg1) hH hgc hgpos hreg
    have heq := integral_sum_reservePay_eq_optimal (n := n) (hg1 := hg1) hH hgc hgpos hreg
      hneg hpos
    unfold iidOptimalRevenue
    rw [← heq, ← anonymousReserveRevenue_eq_ofReal_reservePay hH hgc hgpos hg1 hr.1.le]
    exact le_iSup₂ (f := fun r (_ : r ∈ Ici (0 : ℝ)) => anonymousReserveRevenue (iidLaw n g H) r)
      r hr.1.le

/-- **Ratio `1` on `[0, H]`.** For `n ≥ 1`, `0 < H`, `g` continuous on `[0, H]` and positive at
every point of `[0, H]`, `∫_0^H g = 1`, and a nondecreasing virtual value on `[0, H]`:
`optimalSupportRevenue / AR.toReal = 1`. The denominator is positive, by `iidOptimalRevenue_pos`. -/
theorem iid_regular_density_optimalSupportRevenue_div_ar_eq_one (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    optimalSupportRevenue (iidLaw n g H) /
      (anonymousReserveBenchmark (iidLaw n g H)).toReal = 1 := by
  have hpos := iidOptimalRevenue_pos (n := n) hH hgc hgpos hg1 hreg
  rw [optimalSupportRevenue_iidLaw_eq hH hgc hgpos hg1 hreg,
    anonymousReserveBenchmark_eq_ofReal_iidOptimal hH hgc hgpos hg1 hreg,
    ENNReal.toReal_ofReal hpos.le, div_self hpos.ne']

end MathlibExt.GameTheory.MechanismDesign.TriangularFrontier
