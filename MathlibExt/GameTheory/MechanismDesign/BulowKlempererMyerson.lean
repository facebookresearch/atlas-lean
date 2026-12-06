/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
public import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

@[expose] public section

/-! # Bulow–Klemperer against Myerson's optimal auction

For the product of `commonLaw f h`, the benchmark class `BulowKlemperer.IsAdmissible` of the
Bulow–Klemperer theorem is the class `SingleItemOptimalAuction.IsFeasibleBICIR` of Myerson's
theorem with equal densities and supports (`isAdmissible_iff_isFeasibleBICIR`); this equivalence
needs no assumption on the density.

The two numerical results assume i.i.d. values with a density `f` that is continuous and positive
on `[0, h]`, `h > 0`, with `∫_0^h f = 1`, and a virtual value that is nondecreasing on `[0, h]`.
Under these assumptions:

* `optimalRevenue_eq_integral_sum_optimalPay`: the supremum `optimalRevenue n f h` of the
  expected revenues of the admissible mechanisms equals the expected payments of Myerson's
  virtual-score auction (`SingleItemOptimalAuction.optimalPay`). Since that auction is admissible
  (`SingleItemOptimalAuction.isFeasibleBICIR_optimal` with the reverse implication of
  `isAdmissible_iff_isFeasibleBICIR`), the supremum is attained.
* `integral_sum_optimalPay_le_integral_vickreyPrice`: the expected payments of the virtual-score
  auction with `n` bidders are at most the expected revenue of the no-reserve Vickrey auction
  with `n + 1` bidders.

The comparison is between expected revenues: the virtual-score auction ranks virtual scores and
may withhold the item, while the Vickrey auction ranks raw bids and always sells, so their
allocations can differ. The extra bidder cannot be dropped: with one uniform bidder on `[0, 1]`
the Vickrey auction earns `0`, while the posted price `1/2` is admissible and earns `1/4`.

## References

* J. Bulow and P. Klemperer, "Auctions versus negotiations", *Amer. Econ. Rev.* 86(1) (1996),
  180–194.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
  Lecture 6, Theorem 4.1.
-/

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

open MeasureTheory Set
open SingleParameter (virtualValue)
open SingleItemOptimalAuction (IsFeasibleBICIR optimalPay)

variable {f : ℝ → ℝ} {h : ℝ} {n : ℕ}

/-- **The two benchmark classes coincide.** For any `f` and `h`, with no regularity, continuity
or normalization assumption, a mechanism for `n` bidders is admissible for the product of
`commonLaw f h` with legal reports `[0, h]` exactly when it is feasible, Bayesian incentive
compatible and interim individually rational with integrable payments in the sense of
`SingleItemOptimalAuction.IsFeasibleBICIR`, which uses the same product measure. Reading that
measure as an i.i.d. value law requires normalization. -/
theorem isAdmissible_iff_isFeasibleBICIR {p x : (Fin n → ℝ) → Fin n → ℝ} :
    IsAdmissible (commonLaw f h) 0 h n p x ↔
      IsFeasibleBICIR (fun _ : Fin n => f) (fun _ => h) p x := by
  constructor
  · intro hA
    exact
      { measurable_alloc := hA.measurable_alloc
        alloc_mem := fun t => ⟨fun i => (hA.alloc_mem t i).1, hA.sum_alloc_le t⟩
        integrable_pay := hA.integrable_pay
        integrable_pay_update := hA.integrable_pay_update
        bic := hA.isIncentiveCompatibleOn
        interimIR := hA.utility_nonneg }
  · intro hF
    exact
      { measurable_alloc := hF.measurable_alloc
        alloc_mem := fun t i =>
          SingleItemOptimalAuction.mem_Icc_of_mem_feasibleSet (hF.alloc_mem t) i
        sum_alloc_le := fun t => (hF.alloc_mem t).2
        integrable_pay := hF.integrable_pay
        integrable_pay_update := hF.integrable_pay_update
        isIncentiveCompatibleOn := hF.bic
        utility_nonneg := hF.interimIR }

/-- **Bulow–Klemperer against Myerson's optimal auction** (following the proof of Roughgarden
2013, Lecture 6, Theorem 4.1). Let values be i.i.d. with a density `f` that is continuous and
positive on `[0, h]`, `h > 0`, with `∫_0^h f = 1`, and let the virtual value be nondecreasing on
`[0, h]`. Then for every `n` the expected payments of Myerson's virtual-score auction with `n`
bidders are at most the expected revenue of the no-reserve Vickrey auction with `n + 1`
bidders. -/
theorem integral_sum_optimalPay_le_integral_vickreyPrice (hh : 0 < h)
    (hfc : ContinuousOn f (Icc 0 h)) (hfpos : ∀ t ∈ Icc 0 h, 0 < f t)
    (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) (hreg : MonotoneOn (virtualValue f 0 h hf1) (Icc 0 h)) :
    ∫ t, ∑ i, optimalPay (fun _ : Fin n => f) (fun _ => h) (fun _ => hf1) t i
        ∂(profileLaw n f h) ≤
      ∫ t, vickreyPrice t ∂(profileLaw (n + 1) f h) :=
  integral_sum_pay_le_integral_vickreyPrice hh hfc hfpos hf1 hreg
    (isAdmissible_iff_isFeasibleBICIR.2
      (SingleItemOptimalAuction.isFeasibleBICIR_optimal (hf1 := fun _ => hf1) (fun _ => hh)
        (fun _ => hfc) (fun _ => hfpos) (fun _ => hreg)))

/-- **The optimal revenue equals Myerson's expected payments.** Let values be i.i.d. with a
density `f` that is continuous and positive on `[0, h]`, `h > 0`, with `∫_0^h f = 1`, and let the
virtual value be nondecreasing on `[0, h]`. Then the supremum `optimalRevenue n f h` of the
expected revenues of the admissible mechanisms equals the expected payments of Myerson's
virtual-score auction. This theorem states only the equality. That the auction is itself
admissible, so that the supremum is attained, is `SingleItemOptimalAuction.isFeasibleBICIR_optimal`
combined with the reverse implication of `isAdmissible_iff_isFeasibleBICIR`. -/
theorem optimalRevenue_eq_integral_sum_optimalPay (hh : 0 < h)
    (hfc : ContinuousOn f (Icc 0 h)) (hfpos : ∀ t ∈ Icc 0 h, 0 < f t)
    (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) (hreg : MonotoneOn (virtualValue f 0 h hf1) (Icc 0 h)) :
    optimalRevenue n f h =
      ∫ t, ∑ i, optimalPay (fun _ : Fin n => f) (fun _ => h) (fun _ => hf1) t i
        ∂(profileLaw n f h) := by
  have hG := SingleItemOptimalAuction.isGreatest_optimalRevenue (hf1 := fun _ => hf1)
    (fun _ : Fin n => hh) (fun _ => hfc) (fun _ => hfpos) (fun _ => hreg)
  have hset : {r | ∃ p x, IsAdmissible (commonLaw f h) 0 h n p x ∧
        ∫ t, ∑ i, x t i ∂(profileLaw n f h) = r} =
      {R | ∃ p x, IsFeasibleBICIR (fun _ : Fin n => f) (fun _ => h) p x ∧
        R = ∫ t, ∑ i, x t i ∂(profileLaw n f h)} := by
    ext r
    constructor
    · rintro ⟨p, x, hA, rfl⟩
      exact ⟨p, x, isAdmissible_iff_isFeasibleBICIR.1 hA, rfl⟩
    · rintro ⟨p, x, hF, rfl⟩
      exact ⟨p, x, isAdmissible_iff_isFeasibleBICIR.2 hF, rfl⟩
  unfold optimalRevenue
  rw [hset]
  exact hG.csSup_eq

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
