/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
public import MathlibExt.GameTheory.MechanismDesign.VickreyWinner
public import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Bulow–Klemperer: one more bidder beats the optimal auction

With values drawn i.i.d. from a regular distribution, the no-reserve Vickrey (second-price)
auction with `n + 1` bidders earns in expectation at least as much as every admissible
mechanism with `n` bidders, hence at least their supremum (following Bulow and Klemperer 1996
and the proof of Roughgarden 2013, Lecture 6, Theorem 4.1). The two expectations are over
`n + 1` and over `n` independent draws, on different spaces. The theorem asserts the weak
inequality between expectations; it does not hold pointwise.

## Model

* **Values.** `commonLaw f h` is the value law of `SingleParameter` with a density `f` that is
  continuous and positive on `[0, h]`, `h > 0`, and integrates to `1` there; `profileLaw m f h`
  is its `m`-fold product. Legal reports are `[0, h]`. Every number `n` of bidders is allowed;
  the published theorem takes `n ≥ 1`.
* **Regularity.** The virtual value `t - (1 - F t) / f t` (`SingleParameter.virtualValue`) is
  monotone on `[0, h]`. Roughgarden's Definition 3.1 asks for a strictly increasing virtual value
  and allows the relaxation to a nondecreasing one; the hypothesis here is the relaxed one.
* **Benchmark class.** `IsAdmissible ν a b m p x`: allocation probabilities that are
  measurable, lie in `[0, 1]` and sum to at most `1` at every profile; payments integrable
  jointly and in every legal own-report slice; Bayesian incentive compatibility of the interim
  rules on `[a, b]`; interim individual rationality. A mechanism belongs to it when it is feasible
  with a measurable allocation, its payments are integrable jointly and in every legal
  own-report slice, and almost surely its own-report curves are incentive compatible and
  individually rational (`isAdmissible_of_ae`); dominant-strategy mechanisms with these
  properties qualify.
* **The Vickrey auction** is `QuasilinearMechanism.vickrey (n + 1)`: the least index among the
  highest bids wins and pays `vickreyPrice`, the highest other bid; it always sells.

The bounded-density model is the one covered by the revenue identity
`SingleParameter.integral_sum_payment_eq`. It is narrower than the published settings:
Roughgarden's Lecture 5, §1.3, assumes a bounded support and a density but does not ask the
density to be continuous and positive at every point, and Bulow and Klemperer state the theorem
more generally. Those extensions are not proved in this file. For other i.i.d. private-value
laws, the law-independent argument `integral_sum_pay_le_of_revenue_bounds` reduces the theorem
to Myerson's two analytic facts for the law in question; the paper's affiliated-signal and
common-value model is outside its scope.

## Main results

* `integral_sum_pay_le_integral_vickreyPrice`: the theorem against every admissible mechanism.
* `optimalRevenue_le_integral_vickreyPrice`: against the optimal revenue `optimalRevenue`, the
  supremum over the admissible class.
* `isAdmissible_vickrey`: the Vickrey auction itself belongs to the benchmark class.
* `integral_vickreyPrice_eq`: the expected Vickrey price is the expected virtual value of the
  winner; no regularity is needed.
* `integral_sum_pay_le_of_revenue_bounds`: the argument for an arbitrary i.i.d. law.

## Proof

Following Roughgarden. The fallback auction (`fallbackAlloc`, `fallbackPay`) runs the
`n`-bidder mechanism on the first `n` bidders and gives the extra bidder the unsold probability
for free. It always sells (`sum_fallbackAlloc`), its payments agree with the original ones
profile by profile (`sum_fallbackPay`), so by the marginal link `measurePreserving_init` its
expected revenue is the original one (`integral_sum_fallbackPay`), and it is admissible
(`IsAdmissible.fallback`; for dominant strategies `isIncentiveCompatibleOn_fallback_update`).
Expected revenue is at most expected virtual surplus for every admissible mechanism
(`integral_sum_pay_le_integral_virtualSurplus`), with equality for the Vickrey auction
(`integral_vickreyPrice_eq`). Among allocations that always sell, the highest bidder maximizes
the virtual surplus when the virtual value is monotone (`integral_sum_mul_le_integral_winner`).

## References

* J. Bulow and P. Klemperer, "Auctions versus negotiations", *Amer. Econ. Rev.* 86(1) (1996),
  180–194.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 5
  and Lecture 6 (October 9, 2013), Theorem 4.1.
* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73.
-/

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

open MeasureTheory Set Filter
open SingleParameter (valueLaw virtualValue interimAlloc interimPayment truthfulUtility
  IsIncentiveCompatibleOn)

section Interim

/-- **Interim incentive compatibility from own-report incentive compatibility.** If, for
almost every profile, bidder `i`'s own-report curves are incentive compatible on `[a, b]`, and
the own-report slices are integrable at every legal report, then the interim rules
(Myerson 1981, (4.1)) are incentive compatible on `[a, b]`. -/
theorem isIncentiveCompatibleOn_interim_of_ae {ι : Type*} [DecidableEq ι]
    {μ : Measure (ι → ℝ)} {p x : (ι → ℝ) → ι → ℝ} {i : ι} {a b : ℝ}
    (hIC : ∀ᵐ t ∂μ, IsIncentiveCompatibleOn (fun s => p (Function.update t i s) i)
      (fun s => x (Function.update t i s) i) a b)
    (hp : ∀ s ∈ Icc a b, Integrable (fun t => p (Function.update t i s) i) μ)
    (hx : ∀ s ∈ Icc a b, Integrable (fun t => x (Function.update t i s) i) μ) :
    IsIncentiveCompatibleOn (interimAlloc μ p i) (interimPayment μ x i) a b := by
  intro s hs τ hτ
  unfold truthfulUtility interimAlloc interimPayment
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hp s hs).const_mul τ) (hx s hs),
    ← integral_sub ((hp τ hτ).const_mul τ) (hx τ hτ)]
  refine integral_mono_ae (((hp s hs).const_mul τ).sub (hx s hs))
    (((hp τ hτ).const_mul τ).sub (hx τ hτ)) ?_
  filter_upwards [hIC] with t ht
  exact ht s hs τ hτ

/-- Incentive compatibility on `[a, b]` only depends on the rules on `[a, b]`. -/
theorem isIncentiveCompatibleOn_congr {Q₁ P₁ Q₂ P₂ : ℝ → ℝ} {a b : ℝ}
    (hQ : EqOn Q₁ Q₂ (Icc a b)) (hP : EqOn P₁ P₂ (Icc a b))
    (h : IsIncentiveCompatibleOn Q₁ P₁ a b) : IsIncentiveCompatibleOn Q₂ P₂ a b := by
  intro s hs t ht
  have := h s hs t ht
  unfold truthfulUtility at this ⊢
  rwa [← hQ hs, ← hP hs, ← hQ ht, ← hP ht]

end Interim

section Admissible

/-- **The benchmark class.** A single-item mechanism for bidders `Fin m` whose values are
i.i.d. with law `ν` and whose legal reports are `[a, b]`: an allocation rule `p` (bidder `i`
gets the item with probability `p t i`) and a payment rule `x` (bidder `i` pays `x t i` to the
seller), on every report profile `t`. It is admissible when

* the allocation is measurable, each probability lies in `[0, 1]` and they sum to at most `1`
  at every profile (so withholding is feasible);
* payments are integrable under the product law `ν^m`, and so is every own-report slice
  `t ↦ x (update t i s) i` at a legal report `s ∈ [a, b]`;
* truthful reporting is Bayesian incentive compatible on `[a, b]` against truthful others
  (the interim rules of `SingleParameter`, Myerson 1981, (4.1) and (3.5));
* every legal type gets nonnegative interim utility (interim individual rationality).

Mechanisms whose own-report curves are almost surely incentive compatible and individually
rational belong to this class when they also meet the feasibility, measurability and
integrability conditions (`isAdmissible_of_ae`). -/
structure IsAdmissible (ν : Measure ℝ) (a b : ℝ) (m : ℕ) (p x : (Fin m → ℝ) → Fin m → ℝ) :
    Prop where
  measurable_alloc : ∀ i, Measurable fun t => p t i
  alloc_mem : ∀ t i, p t i ∈ Icc (0 : ℝ) 1
  sum_alloc_le : ∀ t, ∑ i, p t i ≤ 1
  integrable_pay : ∀ i, Integrable (fun t => x t i) (Measure.pi fun _ : Fin m => ν)
  integrable_pay_update : ∀ i, ∀ s ∈ Icc a b,
    Integrable (fun t => x (Function.update t i s) i) (Measure.pi fun _ : Fin m => ν)
  isIncentiveCompatibleOn : ∀ i,
    IsIncentiveCompatibleOn (interimAlloc (Measure.pi fun _ : Fin m => ν) p i)
      (interimPayment (Measure.pi fun _ : Fin m => ν) x i) a b
  utility_nonneg : ∀ i, ∀ s ∈ Icc a b,
    0 ≤ truthfulUtility (interimAlloc (Measure.pi fun _ : Fin m => ν) p i)
      (interimPayment (Measure.pi fun _ : Fin m => ν) x i) s

/-- The mechanism that never sells and charges nothing is admissible. -/
theorem isAdmissible_zero (ν : Measure ℝ) (a b : ℝ) (m : ℕ) :
    IsAdmissible ν a b m (fun _ _ => 0) (fun _ _ => 0) where
  measurable_alloc _ := measurable_const
  alloc_mem _ _ := ⟨le_rfl, zero_le_one⟩
  sum_alloc_le _ := by simp
  integrable_pay _ := integrable_zero _ _ _
  integrable_pay_update _ _ _ := integrable_zero _ _ _
  isIncentiveCompatibleOn _ := by
    intro s _ t _
    simp [truthfulUtility, interimAlloc, interimPayment]
  utility_nonneg _ _ _ := by simp [truthfulUtility, interimAlloc, interimPayment]

/-- **Dominant-strategy mechanisms are admissible.** A feasible measurable allocation rule whose
payments are integrable jointly and in every legal own-report slice, and whose own-report curves
are incentive compatible on `[a, b]` and individually rational for almost every profile of the
other reports, is admissible: the interim rules inherit both properties by integration. -/
theorem isAdmissible_of_ae {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ} {m : ℕ}
    {p x : (Fin m → ℝ) → Fin m → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi fun _ : Fin m => ν))
    (hxs : ∀ i, ∀ s ∈ Icc a b,
      Integrable (fun t => x (Function.update t i s) i) (Measure.pi fun _ : Fin m => ν))
    (hIC : ∀ i, ∀ᵐ t ∂(Measure.pi fun _ : Fin m => ν),
      IsIncentiveCompatibleOn (fun s => p (Function.update t i s) i)
        (fun s => x (Function.update t i s) i) a b)
    (hIR : ∀ i, ∀ s ∈ Icc a b, ∀ᵐ t ∂(Measure.pi fun _ : Fin m => ν),
      0 ≤ s * p (Function.update t i s) i - x (Function.update t i s) i) :
    IsAdmissible ν a b m p x := by
  have hps : ∀ i, ∀ s ∈ Icc a b,
      Integrable (fun t => p (Function.update t i s) i) (Measure.pi fun _ : Fin m => ν) :=
    fun i s _ => Integrable.of_bound ((hpm i).comp measurable_update_left).aestronglyMeasurable 1
      (ae_of_all _ fun t => by
        have := hp (Function.update t i s) i
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [this.1], this.2⟩)
  exact
    { measurable_alloc := hpm
      alloc_mem := hp
      sum_alloc_le := hfeas
      integrable_pay := hx
      integrable_pay_update := hxs
      isIncentiveCompatibleOn := fun i =>
        isIncentiveCompatibleOn_interim_of_ae (hIC i) (hps i) (hxs i)
      utility_nonneg := fun i s hs => by
        unfold truthfulUtility interimAlloc interimPayment
        rw [← integral_const_mul, ← integral_sub ((hps i s hs).const_mul s) (hxs i s hs)]
        exact integral_nonneg_of_ae (hIR i s hs) }

end Admissible

section Fallback

variable {n : ℕ}

/-- **The fallback allocation** (Roughgarden 2013, Lecture 6, proof of Theorem 4.1). With
bidders `Fin (n + 1)`, run the `n`-bidder allocation `p` on the first `n` reports and give the
extra bidder `Fin.last n` the remaining probability `1 - ∑ i, p (Fin.init t) i`. -/
noncomputable def fallbackAlloc (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (p (Fin.init t)) (1 - ∑ i, p (Fin.init t) i)

/-- **The fallback payments.** The first `n` bidders pay what the `n`-bidder rule `x` charges
on the first `n` reports; the extra bidder gets its share of the item for free. -/
noncomputable def fallbackPay (x : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (x (Fin.init t)) 0

@[simp] theorem fallbackAlloc_castSucc (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ)
    (i : Fin n) : fallbackAlloc p t i.castSucc = p (Fin.init t) i := by
  simp [fallbackAlloc]

@[simp] theorem fallbackAlloc_last (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ) :
    fallbackAlloc p t (Fin.last n) = 1 - ∑ i, p (Fin.init t) i := by
  simp [fallbackAlloc]

@[simp] theorem fallbackPay_castSucc (x : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ)
    (i : Fin n) : fallbackPay x t i.castSucc = x (Fin.init t) i := by
  simp [fallbackPay]

@[simp] theorem fallbackPay_last (x : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ) :
    fallbackPay x t (Fin.last n) = 0 := by
  simp [fallbackPay]

/-- **The fallback auction always sells.** -/
theorem sum_fallbackAlloc (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ) :
    ∑ j, fallbackAlloc p t j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- **Payment equality, pointwise.** The fallback auction collects on every profile exactly
what the `n`-bidder mechanism collects on the first `n` reports. -/
theorem sum_fallbackPay (x : (Fin n → ℝ) → Fin n → ℝ) (t : Fin (n + 1) → ℝ) :
    ∑ j, fallbackPay x t j = ∑ i, x (Fin.init t) i := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- **Dominant-strategy incentive compatibility of the fallback auction.** If every own-report
curve of the `n`-bidder mechanism is incentive compatible on `[a, b]`, so is every own-report
curve of the fallback auction: the first `n` bidders face the original curves, and the extra
bidder's share and payment do not depend on its own report. -/
theorem isIncentiveCompatibleOn_fallback_update {a b : ℝ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hIC : ∀ (u : Fin n → ℝ) i, IsIncentiveCompatibleOn (fun s => p (Function.update u i s) i)
      (fun s => x (Function.update u i s) i) a b)
    (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    IsIncentiveCompatibleOn (fun s => fallbackAlloc p (Function.update t j s) j)
      (fun s => fallbackPay x (Function.update t j s) j) a b := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro s _ τ _
    simp [truthfulUtility, Fin.init_update_last]
  · simpa only [fallbackAlloc_castSucc, fallbackPay_castSucc, Fin.init_update_castSucc] using
      hIC (Fin.init t) i

/-- The extra bidder of the fallback auction never gets negative utility when its value is
nonnegative and the original allocation is feasible. -/
theorem fallback_last_utility_nonneg {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hfeas : ∀ u, ∑ i, p u i ≤ 1) {v : ℝ} (hv : 0 ≤ v) (t : Fin (n + 1) → ℝ) :
    0 ≤ v * fallbackAlloc p t (Fin.last n) - fallbackPay x t (Fin.last n) := by
  simp only [fallbackAlloc_last, fallbackPay_last, sub_zero]
  exact mul_nonneg hv (by linarith [hfeas (Fin.init t)])

/-- The first `n` coordinates of a profile depend measurably on it. -/
theorem measurable_init : Measurable (Fin.init : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- **The marginal link.** Forgetting the extra bidder maps the `(n + 1)`-fold product of `ν`
onto the `n`-fold product: the first `n` of `n + 1` independent draws are `n` independent
draws. -/
theorem measurePreserving_init :
    MeasurePreserving (Fin.init : (Fin (n + 1) → ℝ) → Fin n → ℝ)
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
  have h2 := measurePreserving_snd (μ := ν) (ν := Measure.pi fun _ : Fin n => ν)
  convert h2.comp h1 using 1
  funext t
  funext j
  simp [MeasurableEquiv.piFinSuccAbove, Fin.init]

/-- For `g` almost everywhere strongly measurable under the `n`-fold product, integrating
`g` of the first `n` coordinates over `n + 1` draws is integrating `g` over `n` draws. -/
theorem integral_comp_init {g : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (Measure.pi fun _ : Fin n => ν)) :
    ∫ t, g (Fin.init t) ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ u, g u ∂(Measure.pi fun _ : Fin n => ν) := by
  have hmp := measurePreserving_init (n := n) ν
  rw [← hmp.map_eq] at hg ⊢
  exact (integral_map hmp.measurable.aemeasurable hg).symm

/-- A function integrable over `n` draws stays integrable as a function of the first `n` of
`n + 1` draws. -/
theorem integrable_comp_init {g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi fun _ : Fin n => ν)) :
    Integrable (fun t => g (Fin.init t)) (Measure.pi fun _ : Fin (n + 1) => ν) :=
  (measurePreserving_init (n := n) ν).integrable_comp_of_integrable hg

/-- **Expected fallback revenue equals expected original revenue.** If each payment of the
`n`-bidder mechanism is integrable, the expected fallback revenue over `n + 1` independent draws
from `ν` equals the expected original revenue over `n` draws: two different probability
spaces. -/
theorem integral_sum_fallbackPay {x : (Fin n → ℝ) → Fin n → ℝ}
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi fun _ : Fin n => ν)) :
    ∫ t, ∑ j, fallbackPay x t j ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ u, ∑ i, x u i ∂(Measure.pi fun _ : Fin n => ν) := by
  simp_rw [sum_fallbackPay]
  exact integral_comp_init ν (g := fun u => ∑ i, x u i)
    (integrable_finsetSum _ fun i _ => hx i).aestronglyMeasurable

/-- If the allocation coordinates of the original mechanism are measurable, the first `n`
bidders of the fallback auction face its interim allocation. -/
theorem interimAlloc_fallbackAlloc_castSucc {p : (Fin n → ℝ) → Fin n → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (i : Fin n) (s : ℝ) :
    interimAlloc (Measure.pi fun _ : Fin (n + 1) => ν) (fallbackAlloc p) i.castSucc s =
      interimAlloc (Measure.pi fun _ : Fin n => ν) p i s := by
  unfold interimAlloc
  simp only [fallbackAlloc_castSucc, Fin.init_update_castSucc]
  exact integral_comp_init ν (g := fun u => p (Function.update u i s) i)
    ((hpm i).comp measurable_update_left).aestronglyMeasurable

/-- If bidder `i`'s payment slice at the report `s` is almost everywhere strongly measurable,
bidder `i` of the fallback auction faces the interim payment of the original mechanism at
`s`. -/
theorem interimPayment_fallbackPay_castSucc {x : (Fin n → ℝ) → Fin n → ℝ} (i : Fin n) (s : ℝ)
    (hxs : AEStronglyMeasurable (fun u => x (Function.update u i s) i)
      (Measure.pi fun _ : Fin n => ν)) :
    interimPayment (Measure.pi fun _ : Fin (n + 1) => ν) (fallbackPay x) i.castSucc s =
      interimPayment (Measure.pi fun _ : Fin n => ν) x i s := by
  unfold interimPayment
  simp only [fallbackPay_castSucc, Fin.init_update_castSucc]
  exact integral_comp_init ν (g := fun u => x (Function.update u i s) i) hxs

omit [IsProbabilityMeasure ν] in
/-- The extra bidder's interim share is the integral of `1 - ∑ i, p (Fin.init t) i`, whatever
it reports. For a probability law and a measurable feasible allocation, this is the expected
probability that the original mechanism leaves the item unsold. -/
theorem interimAlloc_fallbackAlloc_last (p : (Fin n → ℝ) → Fin n → ℝ) (s : ℝ) :
    interimAlloc (Measure.pi fun _ : Fin (n + 1) => ν) (fallbackAlloc p) (Fin.last n) s =
      ∫ t, (1 - ∑ i, p (Fin.init t) i) ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
  unfold interimAlloc
  simp only [fallbackAlloc_last, Fin.init_update_last]

omit [IsProbabilityMeasure ν] in
/-- The extra bidder pays nothing. -/
theorem interimPayment_fallbackPay_last (x : (Fin n → ℝ) → Fin n → ℝ) (s : ℝ) :
    interimPayment (Measure.pi fun _ : Fin (n + 1) => ν) (fallbackPay x) (Fin.last n) s = 0 := by
  unfold interimPayment
  simp

/-- **The fallback auction is admissible** whenever the `n`-bidder mechanism is and legal
values are nonnegative: it is feasible and always sells, its payments are integrable, it is
Bayesian incentive compatible and interim individually rational. -/
theorem IsAdmissible.fallback {a b : ℝ} (ha : 0 ≤ a) {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsAdmissible ν a b n p x) :
    IsAdmissible ν a b (n + 1) (fallbackAlloc p) (fallbackPay x) where
  measurable_alloc j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fallbackAlloc_last]
      exact measurable_const.sub
        (Finset.measurable_sum _ fun i _ => (hM.measurable_alloc i).comp measurable_init)
    · simp only [fallbackAlloc_castSucc]
      exact (hM.measurable_alloc i).comp measurable_init
  alloc_mem t j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fallbackAlloc_last]
      have h0 : 0 ≤ ∑ i, p (Fin.init t) i :=
        Finset.sum_nonneg fun i _ => (hM.alloc_mem _ i).1
      exact ⟨by linarith [hM.sum_alloc_le (Fin.init t)], by linarith⟩
    · simpa using hM.alloc_mem (Fin.init t) i
  sum_alloc_le t := (sum_fallbackAlloc p t).le
  integrable_pay j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fallbackPay_last]
      exact integrable_zero _ _ _
    · simp only [fallbackPay_castSucc]
      exact integrable_comp_init ν (hM.integrable_pay i)
  integrable_pay_update j s hs := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fallbackPay_last]
      exact integrable_zero _ _ _
    · simp only [fallbackPay_castSucc, Fin.init_update_castSucc]
      exact integrable_comp_init ν (hM.integrable_pay_update i s hs)
  isIncentiveCompatibleOn j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · intro s _ τ _
      simp only [truthfulUtility, interimAlloc_fallbackAlloc_last, interimPayment_fallbackPay_last]
      exact le_rfl
    · exact isIncentiveCompatibleOn_congr
        (fun s _ => (interimAlloc_fallbackAlloc_castSucc ν hM.measurable_alloc i s).symm)
        (fun s hs => (interimPayment_fallbackPay_castSucc ν i s
          (hM.integrable_pay_update i s hs).aestronglyMeasurable).symm)
        (hM.isIncentiveCompatibleOn i)
  utility_nonneg j s hs := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [truthfulUtility, interimAlloc_fallbackAlloc_last, interimPayment_fallbackPay_last,
        sub_zero]
      refine mul_nonneg (ha.trans hs.1) (integral_nonneg fun t => ?_)
      change (0 : ℝ) ≤ 1 - ∑ i, p (Fin.init t) i
      linarith [hM.sum_alloc_le (Fin.init t)]
    · have hQ := interimAlloc_fallbackAlloc_castSucc ν hM.measurable_alloc i s
      have hP := interimPayment_fallbackPay_castSucc ν i s
        (hM.integrable_pay_update i s hs).aestronglyMeasurable
      unfold truthfulUtility at ⊢
      rw [hQ, hP]
      exact hM.utility_nonneg i s hs

end Fallback

section Vickrey

open QuasilinearMechanism (vickrey vickrey_isDSIC vickrey_isIndividuallyRational
  vickrey_isNormalized isDSIC_iff_forall_isIncentiveCompatibleOn)

variable {m : ℕ} [Nonempty (Fin m)]

/-- The highest bid among the bidders other than `j` (`0` if there are none). -/
noncomputable def otherMax (j : Fin m) (b : Fin m → ℝ) : ℝ :=
  if hne : (Finset.univ.erase j).Nonempty then (Finset.univ.erase j).sup' hne b else 0

/-- The Vickrey price is the highest bid among the losers. -/
theorem vickreyPrice_eq_otherMax (b : Fin m → ℝ) :
    vickreyPrice b = otherMax (vickreyWinner b) b := by
  unfold vickreyPrice otherMax
  by_cases hne : (Finset.univ.erase (vickreyWinner b)).Nonempty
  · rw [dite_eq_left (hne.image b), dite_eq_left hne, Finset.max'_eq_sup', Finset.sup'_image]
    rfl
  · rw [dite_eq_right (by rwa [Finset.image_nonempty]), dite_eq_right hne]

omit [Nonempty (Fin m)] in
/-- The highest bid among the bidders other than `j` depends measurably on the profile. -/
theorem measurable_otherMax (j : Fin m) : Measurable (otherMax j) := by
  unfold otherMax
  by_cases hne : (Finset.univ.erase j).Nonempty
  · simp only [dite_eq_left hne]
    have e : (fun b : Fin m → ℝ => (Finset.univ.erase j).sup' hne b) =
        (Finset.univ.erase j).sup' hne (fun k => fun b : Fin m → ℝ => b k) := by
      funext b
      rw [Finset.sup'_apply]
    rw [e]
    exact Finset.measurable_sup' hne fun k _ => measurable_pi_apply k
  · simp only [dite_eq_right hne]
    exact measurable_const

/-- The Vickrey price depends measurably on the profile. -/
theorem measurable_vickreyPrice : Measurable (fun b : Fin m → ℝ => vickreyPrice b) := by
  have e : (fun b : Fin m → ℝ => vickreyPrice b) =
      fun b => ∑ j, if vickreyWinner b = j then otherMax j b else 0 := by
    funext b
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), vickreyPrice_eq_otherMax]
  rw [e]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_vickreyWinner_eq j) (measurable_otherMax j) measurable_const

/-- The Vickrey price is `0` or one of the bids. -/
theorem vickreyPrice_eq_zero_or_exists (b : Fin m → ℝ) :
    vickreyPrice b = 0 ∨ ∃ k, vickreyPrice b = b k := by
  unfold vickreyPrice
  split_ifs with hne
  · right
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    exact ⟨k, hk.symm⟩
  · left
    rfl

/-- With bids in `[0, h]`, the Vickrey price lies in `[0, h]`. -/
theorem vickreyPrice_mem_Icc {h : ℝ} (hh : 0 ≤ h) {b : Fin m → ℝ} (hb : ∀ j, b j ∈ Icc 0 h) :
    vickreyPrice b ∈ Icc 0 h := by
  rcases vickreyPrice_eq_zero_or_exists b with h0 | ⟨k, hk⟩
  · rw [h0]; exact ⟨le_rfl, hh⟩
  · rw [hk]; exact hb k

omit [Nonempty (Fin m)] in
/-- With one bidder the Vickrey price is `0`. -/
theorem vickreyPrice_fin_one (c : Fin 1 → ℝ) : vickreyPrice c = 0 := by
  unfold vickreyPrice
  refine dite_eq_right fun hne => ?_
  exfalso
  obtain ⟨y, hy⟩ := hne
  obtain ⟨k, hk, -⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_erase.mp hk).1 (Subsingleton.elim _ _)

/-- The Vickrey auction gives the item to `vickreyWinner`. -/
theorem vickrey_alloc_apply (t : Fin m → ℝ) (i : Fin m) :
    (vickrey m).alloc t i = if vickreyWinner t = i then 1 else 0 := by
  change (Pi.single (vickreyWinner t) (1 : ℝ) : Fin m → ℝ) i = _
  by_cases hw : vickreyWinner t = i
  · subst hw; simp
  · simp [hw, Ne.symm hw]

/-- Only the Vickrey winner pays, and it pays `vickreyPrice`. -/
theorem vickrey_pay_apply (t : Fin m → ℝ) (i : Fin m) :
    (vickrey m).pay t i = if vickreyWinner t = i then vickreyPrice t else 0 := by
  change (Pi.single (vickreyWinner t) (vickreyPrice t) : Fin m → ℝ) i = _
  by_cases hw : vickreyWinner t = i
  · subst hw; simp
  · simp [hw, Ne.symm hw]

/-- The Vickrey auction always sells: it collects exactly `vickreyPrice`. -/
theorem sum_vickrey_pay (t : Fin m → ℝ) : ∑ i, (vickrey m).pay t i = vickreyPrice t := by
  simp_rw [vickrey_pay_apply]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- Weighting the Vickrey allocation by a function of the bids picks the winner's value. -/
theorem sum_mul_vickrey_alloc (g : ℝ → ℝ) (t : Fin m → ℝ) :
    ∑ i, g (t i) * (vickrey m).alloc t i = g (t (vickreyWinner t)) := by
  simp_rw [vickrey_alloc_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The Vickrey auction always sells. -/
theorem sum_vickrey_alloc (t : Fin m → ℝ) : ∑ i, (vickrey m).alloc t i = 1 := by
  simpa using sum_mul_vickrey_alloc (fun _ => (1 : ℝ)) t

/-- **Computing the Vickrey price.** If bidder `k` is not the winner and bids at least as much
as every other loser, the Vickrey price is `b k`. -/
theorem vickreyPrice_eq_of_forall_le {b : Fin m → ℝ} {k : Fin m} (hk : k ≠ vickreyWinner b)
    (hmax : ∀ j, j ≠ vickreyWinner b → b j ≤ b k) : vickreyPrice b = b k := by
  rw [vickreyPrice_eq_otherMax]
  unfold otherMax
  have hmem : k ∈ Finset.univ.erase (vickreyWinner b) :=
    Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  rw [dite_eq_left ⟨k, hmem⟩]
  exact le_antisymm (Finset.sup'_le _ _ fun j hj => hmax j (Finset.ne_of_mem_erase hj))
    (Finset.le_sup' b hmem)

/-- The Vickrey allocation is measurable. -/
theorem measurable_vickrey_alloc (i : Fin m) : Measurable fun t => (vickrey m).alloc t i := by
  simp_rw [vickrey_alloc_apply]
  exact Measurable.ite (measurableSet_vickreyWinner_eq i) measurable_const measurable_const

/-- The Vickrey payments are measurable. -/
theorem measurable_vickrey_pay (i : Fin m) : Measurable fun t => (vickrey m).pay t i := by
  simp_rw [vickrey_pay_apply]
  exact Measurable.ite (measurableSet_vickreyWinner_eq i) measurable_vickreyPrice
    measurable_const

/-- The Vickrey allocation is a probability. -/
theorem vickrey_alloc_mem (t : Fin m → ℝ) (i : Fin m) : (vickrey m).alloc t i ∈ Icc (0 : ℝ) 1 := by
  rw [vickrey_alloc_apply]
  split_ifs <;> norm_num

omit [Nonempty (Fin m)] in
/-- Overwriting one coordinate of a profile in `[0, h]` with a value in `[0, h]` stays in
`[0, h]`. -/
theorem update_mem_Icc {h : ℝ} {t : Fin m → ℝ} (ht : ∀ j, t j ∈ Icc 0 h) (i : Fin m) {s : ℝ}
    (hs : s ∈ Icc 0 h) (j : Fin m) : Function.update t i s j ∈ Icc 0 h := by
  by_cases hj : j = i
  · subst hj; simpa using hs
  · rw [Function.update_of_ne hj]; exact ht j

omit [Nonempty (Fin m)] in
/-- Almost surely every coordinate of an i.i.d. profile lies in a set carrying the common law. -/
theorem ae_forall_mem (ν : Measure ℝ) [IsProbabilityMeasure ν] {S : Set ℝ}
    (hS : ∀ᵐ s ∂ν, s ∈ S) : ∀ᵐ t ∂(Measure.pi fun _ : Fin m => ν), ∀ j, t j ∈ S := by
  rw [ae_all_iff]
  intro j
  exact Measure.tendsto_eval_ae_ae.eventually hS

omit [Nonempty (Fin m)] in
/-- An integrable function of one coordinate times a measurable probability is integrable. -/
theorem integrable_comp_eval_mul (ν : Measure ℝ) [IsProbabilityMeasure ν] {φ : ℝ → ℝ}
    (hφ : Integrable φ ν) {q : (Fin m → ℝ) → ℝ} (hqm : Measurable q)
    (hq : ∀ t, q t ∈ Icc (0 : ℝ) 1) (j : Fin m) :
    Integrable (fun t => φ (t j) * q t) (Measure.pi fun _ : Fin m => ν) :=
  ((measurePreserving_eval (fun _ => ν) j).integrable_comp_of_integrable hφ).mul_bdd
    hqm.aestronglyMeasurable (c := 1) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hq t).1], (hq t).2⟩)

/-- **Pointwise virtual-surplus optimality of the highest bidder.** If `φ` is monotone on a
set containing every report, then among allocations that always sell (nonnegative shares
summing to `1`), giving the item to a highest bidder maximizes the virtual surplus. -/
theorem sum_mul_le_apply_vickreyWinner {φ : ℝ → ℝ} {S : Set ℝ} (hφ : MonotoneOn φ S)
    {t : Fin m → ℝ} (ht : ∀ j, t j ∈ S) {q : Fin m → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) : ∑ j, φ (t j) * q j ≤ φ (t (vickreyWinner t)) := by
  calc ∑ j, φ (t j) * q j ≤ ∑ j, φ (t (vickreyWinner t)) * q j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (hφ (ht j) (ht _) (vickreyWinner_max t j)) (hq0 j)
    _ = φ (t (vickreyWinner t)) := by rw [← Finset.mul_sum, hq1, mul_one]

/-- **The Vickrey allocation is virtual-surplus optimal among auctions that always sell**
(Roughgarden 2013, Lecture 6, the final paragraph of the proof of Theorem 4.1). For any i.i.d.
law `ν`, any `φ` integrable under `ν` and monotone on a set carrying `ν`, and any allocation
with measurable coordinates in `[0, 1]` summing to `1`, the expected `φ`-surplus is at most
the expected `φ` of the Vickrey winner. -/
theorem integral_sum_mul_le_integral_winner (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {φ : ℝ → ℝ} {S : Set ℝ} (hreg : MonotoneOn φ S) (hS : ∀ᵐ s ∂ν, s ∈ S)
    (hφ : Integrable φ ν) {q : (Fin m → ℝ) → Fin m → ℝ} (hqm : ∀ j, Measurable fun t => q t j)
    (hq : ∀ t j, q t j ∈ Icc (0 : ℝ) 1) (hsum : ∀ t, ∑ j, q t j = 1) :
    ∫ t, ∑ j, φ (t j) * q t j ∂(Measure.pi fun _ : Fin m => ν) ≤
      ∫ t, φ (t (vickreyWinner t)) ∂(Measure.pi fun _ : Fin m => ν) := by
  have hR : Integrable (fun t => φ (t (vickreyWinner t))) (Measure.pi fun _ : Fin m => ν) := by
    simp_rw [← sum_mul_vickrey_alloc φ]
    exact integrable_finsetSum _ fun j _ =>
      integrable_comp_eval_mul ν hφ (measurable_vickrey_alloc j)
        (fun t => vickrey_alloc_mem t j) j
  refine integral_mono_ae (integrable_finsetSum _ fun j _ =>
    integrable_comp_eval_mul ν hφ (hqm j) (fun t => hq t j) j) hR ?_
  filter_upwards [ae_forall_mem ν hS] with t ht
  exact sum_mul_le_apply_vickreyWinner hreg ht (fun j => (hq t j).1) (hsum t)

/-- **The Vickrey auction is admissible** for every i.i.d. law carried by `[a, b]` with
`0 ≤ a`: it is feasible, its payments are integrable, and dominant-strategy incentive
compatibility and individual rationality integrate to the interim properties. -/
theorem isAdmissible_vickrey (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ} (ha : 0 ≤ a)
    (hS : ∀ᵐ s ∂ν, s ∈ Icc a b) : IsAdmissible ν a b m (vickrey m).alloc (vickrey m).pay := by
  have hsupp : ∀ᵐ t ∂(Measure.pi fun _ : Fin m => ν), ∀ j, t j ∈ Icc a b := ae_forall_mem ν hS
  -- On profiles of legal reports, which carry the product law, each payment lies in `[0, b]`;
  -- this bound gives integrability. Reports outside `[a, b]` can be charged more.
  have hpay_bd : ∀ c : Fin m → ℝ, (∀ j, c j ∈ Icc 0 b) → ∀ i, ‖(vickrey m).pay c i‖ ≤ b := by
    intro c hc i
    have hb : 0 ≤ b := (hc (Classical.arbitrary _)).1.trans (hc (Classical.arbitrary _)).2
    rw [vickrey_pay_apply]
    have hp := vickreyPrice_mem_Icc hb hc
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2
    · simpa using hb
  have hIcc0 : ∀ {t : Fin m → ℝ}, (∀ j, t j ∈ Icc a b) → ∀ j, t j ∈ Icc 0 b :=
    fun ht j => ⟨ha.trans (ht j).1, (ht j).2⟩
  refine isAdmissible_of_ae measurable_vickrey_alloc vickrey_alloc_mem
    (fun t => (sum_vickrey_alloc t).le)
    (fun i => Integrable.of_bound (measurable_vickrey_pay i).aestronglyMeasurable b
      (by filter_upwards [hsupp] with t ht; exact hpay_bd t (hIcc0 ht) i))
    (fun i s hs => Integrable.of_bound
      ((measurable_vickrey_pay i).comp measurable_update_left).aestronglyMeasurable b
      (by
        filter_upwards [hsupp] with t ht
        exact hpay_bd _ (update_mem_Icc (hIcc0 ht) i ⟨ha.trans hs.1, hs.2⟩) i))
    (fun i => ?_) (fun i s hs => ?_)
  · filter_upwards [hsupp] with t ht
    have h0 := (isDSIC_iff_forall_isIncentiveCompatibleOn _).1 vickrey_isDSIC i t
      (fun j => (hIcc0 ht j).1) b
    intro s hs τ hτ
    exact h0 s ⟨ha.trans hs.1, hs.2⟩ τ ⟨ha.trans hτ.1, hτ.2⟩
  · filter_upwards [hsupp] with t ht
    have := vickrey_isIndividuallyRational i s t (ha.trans hs.1) (fun j => (hIcc0 ht j).1)
    unfold QuasilinearMechanism.utility at this
    exact this

/-- **Bulow–Klemperer from Myerson's revenue bounds, for any i.i.d. law.** Let `ν` be a
probability law of values with legal reports `[a, b]`, `0 ≤ a`, and `φ` an integrable function
monotone on a set carrying `ν`. Suppose the two analytic facts of Myerson's theory hold for
`ν` and `φ` with `n + 1` bidders:

* `hMyerson`: every admissible mechanism earns at most its expected `φ`-surplus;
* `hVickrey`: the no-reserve Vickrey auction earns exactly the expected `φ` of the winner.

Then every admissible mechanism on `n` bidders earns at most the expected Vickrey price with
`n + 1` bidders.

The proof is Roughgarden's: the fallback auction built from the mechanism has the same expected
revenue (`integral_sum_fallbackPay`), is admissible and always sells (`IsAdmissible.fallback`),
and the Vickrey allocation maximizes the expected `φ`-surplus among auctions that always sell
(`integral_sum_mul_le_integral_winner`). -/
theorem integral_sum_pay_le_of_revenue_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) {φ : ℝ → ℝ} {S : Set ℝ} (hreg : MonotoneOn φ S)
    (hS : ∀ᵐ s ∂ν, s ∈ S) (hφ : Integrable φ ν) {n : ℕ}
    (hMyerson : ∀ q y, IsAdmissible ν a b (n + 1) q y →
      ∫ t, ∑ j, y t j ∂(Measure.pi fun _ : Fin (n + 1) => ν) ≤
        ∫ t, ∑ j, φ (t j) * q t j ∂(Measure.pi fun _ : Fin (n + 1) => ν))
    (hVickrey : ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ t, φ (t (vickreyWinner t)) ∂(Measure.pi fun _ : Fin (n + 1) => ν))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hM : IsAdmissible ν a b n p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin n => ν) ≤
      ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
  -- Background, not used here: `hMyerson` can only hold when `ν` is carried by `[a, b]`, since
  -- otherwise a mechanism that never sells and charges only for reports outside `[a, b]` is
  -- admissible. The instances discharge `hMyerson` for laws carried by `[a, b]`.
  have hA := hM.fallback ν ha
  calc ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin n => ν)
      = ∫ t, ∑ j, fallbackPay x t j ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        (integral_sum_fallbackPay ν hM.integrable_pay).symm
    _ ≤ ∫ t, ∑ j, φ (t j) * fallbackAlloc p t j ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        hMyerson _ _ hA
    _ ≤ ∫ t, φ (t (vickreyWinner t)) ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        integral_sum_mul_le_integral_winner ν hreg hS hφ hA.measurable_alloc hA.alloc_mem
          (sum_fallbackAlloc p)
    _ = ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin (n + 1) => ν) := hVickrey.symm

end Vickrey

section BoundedDensity

/-! ### The bounded-density model

Values are i.i.d. with a continuous density `f` that is positive on `[0, h]`, `h > 0`, and
integrates to `1` there (the value law of `SingleParameter`); regularity is monotonicity of
the virtual value on `[0, h]`. -/

variable {f : ℝ → ℝ} {h : ℝ}

/-- **The common value law**: the value law of `SingleParameter`, that is Lebesgue measure on
`[0, h]` with density `max (f t) 0`. It is a probability measure when `h > 0` and `f` is
continuous and positive on `[0, h]` with integral `1` there (`isProbabilityMeasure_commonLaw`). -/
noncomputable abbrev commonLaw (f : ℝ → ℝ) (h : ℝ) : Measure ℝ :=
  valueLaw (fun _ : Unit => f) (fun _ => 0) (fun _ => h) ()

/-- **The i.i.d. profile law** of `m` bidders: the `m`-fold product of `commonLaw f h`. Laws for
different bidder counts live on different spaces `Fin m → ℝ`. -/
noncomputable abbrev profileLaw (m : ℕ) (f : ℝ → ℝ) (h : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => commonLaw f h

/-- The profile law is the product of the value laws of `SingleParameter`. -/
theorem profileLaw_eq_pi_valueLaw (m : ℕ) :
    profileLaw m f h = Measure.pi (valueLaw (fun _ : Fin m => f) (fun _ => 0) (fun _ => h)) :=
  rfl

/-- If `h > 0` and `f` is continuous and positive on `[0, h]` with integral `1` there, the common
value law is a probability measure. -/
theorem isProbabilityMeasure_commonLaw (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
    (hfpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) :
    IsProbabilityMeasure (commonLaw f h) :=
  SingleParameter.isProbabilityMeasure_valueLaw (f := fun _ : Unit => f) (a := fun _ => 0)
    (b := fun _ => h) (i := ()) hh hfc hfpos hf1

/-- The value law puts no mass outside `[0, h]`. -/
theorem ae_commonLaw_mem_Icc : ∀ᵐ s ∂(commonLaw f h), s ∈ Icc 0 h := by
  refine ae_iff.mpr ?_
  have h0 : (volume.restrict (Icc (0 : ℝ) h)) (Icc 0 h)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  exact withDensity_absolutelyContinuous _ _ h0

/-- If `h > 0` and `f` is continuous and positive on `[0, h]`, the virtual value is continuous on
`[0, h]`. -/
private theorem continuousOn_virtualValue (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
    (hfpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) :
    ContinuousOn (virtualValue f 0 h hf1) (Icc 0 h) := by
  have hInt : IntegrableOn f (uIcc 0 h) volume := by
    rw [uIcc_of_le hh.le]
    exact hfc.integrableOn_Icc
  have hF : ContinuousOn (fun s => ∫ u in (0 : ℝ)..s, f u) (Icc 0 h) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hInt
    rwa [uIcc_of_le hh.le] at this
  have hdiv : ContinuousOn ((fun s => 1 - ∫ u in (0 : ℝ)..s, f u) / f) (Icc 0 h) :=
    (continuousOn_const.sub hF).div hfc (fun s hs => ne_of_gt (hfpos s hs))
  exact continuousOn_id.sub hdiv

/-- If `h > 0` and `f` is continuous and positive on `[0, h]` with integral `1` there, the
virtual value is integrable under the common value law. -/
theorem integrable_virtualValue (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
    (hfpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) :
    Integrable (virtualValue f 0 h hf1) (commonLaw f h) := by
  have := isProbabilityMeasure_commonLaw hh hfc hfpos hf1
  -- The virtual value is continuous, hence bounded, on `[0, h]`, which carries the law.
  obtain ⟨x, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hh.le)
    (continuousOn_virtualValue hh hfc hfpos hf1).norm
  have hφ : AEStronglyMeasurable (virtualValue f 0 h hf1) (commonLaw f h) := by
    have h1 : AEStronglyMeasurable (virtualValue f 0 h hf1) (volume.restrict (Icc 0 h)) :=
      ((continuousOn_virtualValue hh hfc hfpos hf1).aemeasurable
        measurableSet_Icc).aestronglyMeasurable
    exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
  refine Integrable.of_bound hφ ‖virtualValue f 0 h hf1 x‖ ?_
  filter_upwards [ae_commonLaw_mem_Icc] with s hs
  exact hxmax hs

/-- **Myerson's revenue bound in the bounded-density model** (from Myerson 1981, (4.12)). If
`h > 0` and `f` is continuous and positive on `[0, h]` with integral `1` there, every admissible
mechanism earns at most its expected virtual surplus. -/
theorem integral_sum_pay_le_integral_virtualSurplus (hh : 0 < h)
    (hfc : ContinuousOn f (Icc 0 h)) (hfpos : ∀ t ∈ Icc 0 h, 0 < f t)
    (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) {m : ℕ} {p x : (Fin m → ℝ) → Fin m → ℝ}
    (hA : IsAdmissible (commonLaw f h) 0 h m p x) :
    ∫ t, ∑ i, x t i ∂(profileLaw m f h) ≤
      ∫ t, ∑ i, virtualValue f 0 h hf1 (t i) * p t i ∂(profileLaw m f h) := by
  have key : ∫ t, ∑ i, x t i ∂(profileLaw m f h) =
      ∫ t, ∑ i, virtualValue f 0 h hf1 (t i) * p t i ∂(profileLaw m f h) -
        ∑ i, truthfulUtility (interimAlloc (profileLaw m f h) p i)
          (interimPayment (profileLaw m f h) x i) 0 :=
    SingleParameter.integral_sum_payment_eq (fun _ : Fin m => f) (fun _ => 0) (fun _ => h)
      (fun _ => hh) (fun _ => hfc) (fun _ => hfpos) (fun _ => hf1) hA.measurable_alloc
      hA.alloc_mem hA.integrable_pay hA.integrable_pay_update hA.isIncentiveCompatibleOn
  -- Interim individual rationality at the lowest type `0` makes the subtracted utilities
  -- nonnegative.
  have hU : 0 ≤ ∑ i, truthfulUtility (interimAlloc (profileLaw m f h) p i)
      (interimPayment (profileLaw m f h) x i) 0 :=
    Finset.sum_nonneg fun i _ => hA.utility_nonneg i 0 ⟨le_rfl, hh.le⟩
  linarith

section VickreyRevenue

open QuasilinearMechanism (vickrey vickrey_isDSIC vickrey_isNormalized
  isDSIC_iff_forall_isIncentiveCompatibleOn)

variable {m : ℕ} [Nonempty (Fin m)]

/-- **Revenue of the Vickrey auction as expected virtual surplus.** If `h > 0` and `f` is
continuous and positive on `[0, h]` with integral `1` there, then under the i.i.d. law the
expected Vickrey price equals the expected virtual value of the winner: Myerson's identity
(4.12) for the no-reserve Vickrey auction. No regularity is needed here. -/
theorem integral_vickreyPrice_eq (hh : 0 < h) (hfc : ContinuousOn f (Icc 0 h))
    (hfpos : ∀ t ∈ Icc 0 h, 0 < f t) (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) :
    ∫ t, vickreyPrice t ∂(profileLaw m f h) =
      ∫ t, virtualValue f 0 h hf1 (t (vickreyWinner t)) ∂(profileLaw m f h) := by
  have := isProbabilityMeasure_commonLaw hh hfc hfpos hf1
  have hsupp : ∀ᵐ t ∂(profileLaw m f h), ∀ j, t j ∈ Icc 0 h := ae_forall_mem _ ae_commonLaw_mem_Icc
  have hA := isAdmissible_vickrey (m := m) (commonLaw f h) le_rfl ae_commonLaw_mem_Icc
  have key : ∫ t, ∑ i, (vickrey m).pay t i ∂(profileLaw m f h) =
      ∫ t, ∑ i, virtualValue f 0 h hf1 (t i) * (vickrey m).alloc t i ∂(profileLaw m f h) -
        ∑ i, truthfulUtility (interimAlloc (profileLaw m f h) (vickrey m).alloc i)
          (interimPayment (profileLaw m f h) (vickrey m).pay i) 0 :=
    SingleParameter.integral_sum_payment_eq (fun _ : Fin m => f) (fun _ => 0)
    (fun _ => h) (fun _ => hh) (fun _ => hfc) (fun _ => hfpos) (fun _ => hf1)
    hA.measurable_alloc hA.alloc_mem hA.integrable_pay hA.integrable_pay_update
    hA.isIncentiveCompatibleOn
  -- A bidder reporting `0` pays nothing, so the lowest type's interim utility is `0`.
  have hU : ∀ i, truthfulUtility (interimAlloc (profileLaw m f h) (vickrey m).alloc i)
      (interimPayment (profileLaw m f h) (vickrey m).pay i) 0 = 0 := by
    intro i
    unfold truthfulUtility interimPayment
    rw [integral_eq_zero_of_ae]
    · ring
    · filter_upwards [hsupp] with t ht
      exact vickrey_isNormalized i t (fun j => (ht j).1)
  have hU' : ∑ i, truthfulUtility (interimAlloc (profileLaw m f h) (vickrey m).alloc i)
      (interimPayment (profileLaw m f h) (vickrey m).pay i) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => hU i
  calc ∫ t, vickreyPrice t ∂(profileLaw m f h)
      = ∫ t, ∑ i, (vickrey m).pay t i ∂(profileLaw m f h) := by simp_rw [sum_vickrey_pay]
    _ = ∫ t, ∑ i, virtualValue f 0 h hf1 (t i) * (vickrey m).alloc t i
          ∂(profileLaw m f h) := by
        rw [key, hU', sub_zero]
    _ = ∫ t, virtualValue f 0 h hf1 (t (vickreyWinner t)) ∂(profileLaw m f h) := by
        simp_rw [sum_mul_vickrey_alloc]

end VickreyRevenue

/-- **The Bulow–Klemperer theorem**, bounded-density model (following Bulow and Klemperer 1996
and the proof of Roughgarden 2013, Lecture 6, Theorem 4.1, which takes `n ≥ 1` and compares
with the optimal reserve auction). Let values be i.i.d. with a continuous density `f`,
positive on `[0, h]` with `h > 0` and integrating to `1` there, and let the distribution be
regular: the virtual value `t - (1 - F t) / f t` is monotone on `[0, h]`. Then for every
number `n` of bidders and every admissible mechanism `(p, x)` for `n` bidders (`IsAdmissible`:
feasible, Bayesian incentive compatible and interim individually rational with integrable
payments), the expected revenue of the no-reserve Vickrey auction with `n + 1` bidders is at
least the expected revenue of `(p, x)` with `n` bidders. The two expectations are over `n + 1`
and `n` independent draws. The theorem asserts the weak inequality between expectations; it
does not hold pointwise. -/
theorem integral_sum_pay_le_integral_vickreyPrice (hh : 0 < h)
    (hfc : ContinuousOn f (Icc 0 h)) (hfpos : ∀ t ∈ Icc 0 h, 0 < f t)
    (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) (hreg : MonotoneOn (virtualValue f 0 h hf1) (Icc 0 h))
    {n : ℕ} {p x : (Fin n → ℝ) → Fin n → ℝ} (hM : IsAdmissible (commonLaw f h) 0 h n p x) :
    ∫ t, ∑ i, x t i ∂(profileLaw n f h) ≤ ∫ t, vickreyPrice t ∂(profileLaw (n + 1) f h) := by
  have := isProbabilityMeasure_commonLaw hh hfc hfpos hf1
  exact integral_sum_pay_le_of_revenue_bounds (commonLaw f h) le_rfl hreg ae_commonLaw_mem_Icc
    (integrable_virtualValue hh hfc hfpos hf1)
    (fun _ _ hA => integral_sum_pay_le_integral_virtualSurplus hh hfc hfpos hf1 hA)
    (integral_vickreyPrice_eq hh hfc hfpos hf1) hM

/-- **The optimal expected revenue** with `m` bidders: `sSup` of the expected revenues of the
admissible mechanisms. The set is nonempty (`isAdmissible_zero`). Under the hypotheses of
`optimalRevenue_le_integral_vickreyPrice` it is bounded above, so this is its least upper
bound; on a set that is unbounded above, `sSup` takes the junk value `0`. -/
noncomputable def optimalRevenue (m : ℕ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup {r | ∃ p x, IsAdmissible (commonLaw f h) 0 h m p x ∧ ∫ t, ∑ i, x t i ∂(profileLaw m f h) = r}

/-- **Bulow–Klemperer against the optimal revenue.** Let values be i.i.d. with a continuous
density `f`, positive on `[0, h]` with `h > 0` and integrating to `1` there, and let the virtual
value be monotone on `[0, h]`. Then the optimal expected revenue with `n` bidders, the supremum
over all admissible mechanisms (attained or not), is at most the expected no-reserve Vickrey
revenue with `n + 1` bidders. -/
theorem optimalRevenue_le_integral_vickreyPrice (hh : 0 < h)
    (hfc : ContinuousOn f (Icc 0 h)) (hfpos : ∀ t ∈ Icc 0 h, 0 < f t)
    (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) (hreg : MonotoneOn (virtualValue f 0 h hf1) (Icc 0 h))
    (n : ℕ) : optimalRevenue n f h ≤ ∫ t, vickreyPrice t ∂(profileLaw (n + 1) f h) := by
  refine csSup_le ⟨_, _, _, isAdmissible_zero (commonLaw f h) 0 h n, rfl⟩ ?_
  rintro r ⟨p, x, hA, rfl⟩
  exact integral_sum_pay_le_integral_vickreyPrice hh hfc hfpos hf1 hreg hA

end BoundedDensity

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
