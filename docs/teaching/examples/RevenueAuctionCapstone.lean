/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueCertificate.ThreeType
import MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue
import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue.ScalarBenchmarks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Auction labs: certificates, benchmark classes and capstone (weeks 8, 11, 12, 14) -/

namespace AuctionCourse.Capstone

open MathlibExt.GameTheory.MechanismDesign
open scoped BigOperators
noncomputable section

section Certificates

open FiniteRevenueProgram hiding utility
open ThreeTypeRevenue

private abbrev OneType (_ : Unit) := Unit
private def oneValue : ∀ i : Unit, OneType i → Unit → ℝ := fun _ _ _ ↦ 2
private def onePrior : (∀ i : Unit, OneType i) → ℝ := fun _ ↦ 1

private def oneCertificate :
    UpperCertificate (ExPostUpperRow.lhs oneValue) (revenueRow onePrior) where
  size := 1
  row := fun _ ↦ .ir () (fun _ ↦ ())
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  massWeight := fun _ ↦ 2
  stationarity := by
    ext x
    simp [revenueRow, onePrior, ExPostUpperRow.lhs, exPostIRRow, utilityRow_apply, massRow,
      oneValue, smul_eq_mul]

/-- 8A. For one type worth 2, the IR row and twice the mass row certify the upper bound 2. -/
theorem w08_calculation {x : Point OneType Unit} (hx : ExPostFeasible oneValue x) :
    revenueRow onePrior x ≤ 2 := by
  simpa [UpperCertificate.bound, oneCertificate, ExPostUpperRow.rhs] using
    exPost_revenue_le_bound oneCertificate hx

/-- 8B. The deterministic menu is a feasible lower witness meeting the global upper bound. -/
theorem w08_derivation :
    revenueCertificate.bound ExPostUpperRow.rhs = 7 / 2 ∧
      revenueRow typePrior (ofMechanism (menuMechanism .deterministic)) = 7 / 2 ∧
      exPostOPT allocationValue typePrior = 7 / 2 ∧
      bayesOPT allocationValue typePrior typePrior_nonneg typePrior_sum = 7 / 2 := by
  refine ⟨revenueCertificate_bound, ?_, exPostOPT_eq, bayesOPT_eq⟩
  rw [revenueRow_menuPoint, deterministic_revenue]

private def fullCharge (t : BuyerType) : ExpectedOutcome :=
  if t = .high then ⟨fun _ ↦ 1, 6⟩ else menuRule .deterministic t

/-- 8C. Charging 2, 2 and 6 fits capacity and IR but violates high-to-low IC. -/
theorem w08_counterexample : Feasible fullCharge ∧ IndividuallyRational fullCharge ∧
    revenue fullCharge = 4 ∧ ¬ Truthful fullCharge := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t j
    cases t <;> cases j <;> norm_num [fullCharge, menuRule, chosen, menuOutcome, coinMean, gets, indicator]
  · intro t
    cases t <;> norm_num [fullCharge, utility, value, menuRule, chosen,
      menuOutcome, coinMean, gets, indicator, charge]
  · rw [revenue, average_eq]
    norm_num [fullCharge, menuRule, chosen, menuOutcome, coinMean, charge]
  · intro h
    have h' := h .high .left
    norm_num [fullCharge, utility, value, menuRule, chosen, menuOutcome, coinMean,
      gets, indicator, charge] at h'

end Certificates

section RivalSlices

open ThreeTypeRevenue
open FiniteMonopolyRevenue (postedAllocation postedPrice_feasible
  postedPrice_incentiveCompatible postedPrice_individuallyRational postedRevenue
  postedRevenue_le_of_candidates expectedPayment expectedPayment_le_of_postedRevenue_le
  tailMass)

/-- Hold the second bid fixed and apply the finite one-buyer revenue theorem. Only reports
in the increasing list are used; the second buyer's value distribution plays no role. -/
private theorem fixedRivalBound {A B : Type} {n : ℕ} (M : ScalarAuction A B) (v : A → ℝ) (w : B → ℝ)
    (ic : M.DSIC v w) (ir : M.IR v w) (b : B) (rep : Fin (n + 1) → A)
    (μ : Fin (n + 1) → ℝ) (hIncreasing : StrictMono (v ∘ rep)) (pos : ∀ i, 0 ≤ μ i) (R : ℝ)
    (prices : ∀ p, 0 ≤ p → postedRevenue (v ∘ rep) μ p ≤ R) :
    expectedPayment μ (fun i ↦ M.pay (rep i) b .first) ≤ R := by
  apply expectedPayment_le_of_postedRevenue_le (q := fun i ↦ M.alloc (rep i) b .first) hIncreasing
  · intro i
    exact ⟨M.nonneg _ _ _, by linarith only [M.capacity (rep i) b, M.nonneg (rep i) b .second]⟩
  · intro i j
    let θ : ∀ k, ScalarReports A B k := fun k ↦ match k with
      | .first => rep i
      | .second => b
    have hi := ic .first θ (rep j)
    change v (rep i) * M.alloc (Function.update θ .first (rep j) .first)
      (Function.update θ .first (rep j) .second) .first - M.pay
      (Function.update θ .first (rep j) .first) (Function.update θ .first (rep j) .second) .first ≤ _ at hi
    simpa only [Function.update_self, Function.update_of_ne (by decide : Bidder.second ≠ .first), θ,
      Function.comp_apply] using hi
  · intro i
    exact (ir (rep i) b).1
  · exact pos
  · exact prices

private def itemReport (i : Fin 3) : ItemBid := if i = 0 then .zero else if i = 1 then .two else .three
private def itemMass (i : Fin 3) : ℝ := if i = 2 then 1 / 2 else 1 / 4
private def bundleReport (i : Fin 2) : Bool := i = 1
private def bundleMass (_ : Fin 2) : ℝ := 1 / 2

/-- 11A. The first bidder's bound comes from the one-good theorem at each fixed rival bid. -/
theorem w11_calculation (j : Item) (M : ItemAuction) (b : Bool)
    (ic : M.DSIC itemBidValue bitValue) (ir : M.IR itemBidValue bitValue) :
    average (fun t ↦ M.pay (firstItemBid j t) b .first) ≤ 3 / 2 := by
  have h := fixedRivalBound (n := 2) M itemBidValue bitValue ic ir b itemReport itemMass
    (by intro a c hac; fin_cases a <;> fin_cases c <;> norm_num [itemReport, itemBidValue] at *)
    (by intro i; fin_cases i <;> norm_num [itemMass]) (3 / 2)
    (by
      intro p hp
      apply postedRevenue_le_of_candidates (fun i ↦ by fin_cases i <;> norm_num [itemMass]) (by norm_num) _ hp
      intro i _
      unfold postedRevenue tailMass
      rw [Fin.sum_univ_three]
      fin_cases i <;> norm_num [itemMass, itemReport, itemBidValue])
  rw [expectedPayment, Fin.sum_univ_three] at h
  rw [average_eq]
  cases j <;> norm_num [firstItemBid, itemReport, itemMass] at * <;> linarith

/-- Merging the two low types with bundle value two gives an equally weighted two-point law. -/
private theorem bundleFixedViaScalar (M : BundleAuction) (b : Fin 3)
    (ic : M.DSIC firstBundleValue secondBundleValue) (ir : M.IR firstBundleValue secondBundleValue) :
    average (fun t ↦ M.pay (firstBundleBid t) b .first) ≤ 3 := by
  have h := fixedRivalBound (n := 1) M firstBundleValue secondBundleValue ic ir b bundleReport bundleMass
    (by intro a c hac; fin_cases a <;> fin_cases c <;> norm_num [bundleReport, firstBundleValue] at *)
    (by intro i; norm_num [bundleMass]) 3
    (by
      intro p hp
      apply postedRevenue_le_of_candidates (fun i ↦ by norm_num [bundleMass]) (by norm_num) _ hp
      intro i _
      unfold postedRevenue tailMass
      rw [Fin.sum_univ_two]
      fin_cases i <;> norm_num [bundleMass, bundleReport, firstBundleValue])
  rw [expectedPayment, Fin.sum_univ_two] at h
  rw [average_eq]
  norm_num [firstBundleBid, bundleReport, bundleMass] at *
  linarith

/-- 11B. Average the slices against the independent rival, not the other item coordinate. -/
theorem w11_derivation (j : Item) (M : ItemAuction) (B : BundleAuction)
    (hM : M.DSIC itemBidValue bitValue) (hMI : M.IR itemBidValue bitValue)
    (hB : B.DSIC firstBundleValue secondBundleValue)
    (hBI : B.IR firstBundleValue secondBundleValue) :
    jointAverage (fun t s ↦ M.pay (firstItemBid j t) (highBit s j) .first) ≤ 3 / 2 ∧
      jointAverage (fun t s ↦ B.pay (firstBundleBid t) (secondBundleBid s) .first) ≤ 3 := by
  constructor
  · rw [jointAverage_flip, secondAverage_eq]
    linarith only [w11_calculation j M (highBit (false, false) j) hM hMI,
      w11_calculation j M (highBit (false, true) j) hM hMI,
      w11_calculation j M (highBit (true, false) j) hM hMI,
      w11_calculation j M (highBit (true, true) j) hM hMI]
  · rw [jointAverage_flip, secondAverage_eq]
    linarith only [bundleFixedViaScalar B (secondBundleBid (false, false)) hB hBI,
      bundleFixedViaScalar B (secondBundleBid (false, true)) hB hBI,
      bundleFixedViaScalar B (secondBundleBid (true, false)) hB hBI,
      bundleFixedViaScalar B (secondBundleBid (true, true)) hB hBI]

private def sharedValue (b : Bool) : ℝ := if b then 2 else 1
private def signalAuction : ScalarAuction Bool Bool where
  alloc a b i := if i = .first then postedAllocation (sharedValue b) (sharedValue a) else 0
  pay a b i := if i = .first then
    FiniteMonopolyRevenue.postedPayment (sharedValue b) (sharedValue a) else 0
  nonneg a b i := by cases i <;> simp [(postedPrice_feasible (sharedValue b) (sharedValue a)).1]
  capacity a b := by simp [(postedPrice_feasible (sharedValue b) (sharedValue a)).2]

/-- 11C. The rival reports the same fair value; conditioning can beat the marginal monopoly. -/
theorem w11_counterexample : signalAuction.DSIC sharedValue sharedValue ∧
    signalAuction.IR sharedValue sharedValue ∧
    expectedPayment (fun _ ↦ 1 / 2) (fun b ↦ signalAuction.pay b b .first) = 3 / 2 ∧
    ∀ price, 0 ≤ price → postedRevenue sharedValue (fun _ ↦ 1 / 2) price ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i bids r
    cases i
    · simpa [signalAuction] using
        postedPrice_incentiveCompatible (sharedValue (bids .second)) (sharedValue (bids .first))
          (sharedValue r)
    · simp [signalAuction]
  · intro a b
    simpa [signalAuction] using postedPrice_individuallyRational (sharedValue b) (sharedValue a)
  · norm_num [expectedPayment, signalAuction, Fintype.sum_bool, sharedValue,
      FiniteMonopolyRevenue.postedPayment]
  · intro price hp
    refine postedRevenue_le_of_candidates (fun _ ↦ by norm_num) (by norm_num) (fun i _ ↦ ?_) hp
    cases i <;> norm_num [postedRevenue, tailMass, Fintype.sum_bool, sharedValue]

end RivalSlices

section LabeledCapstone

open ThreeTypeRevenue

-- These literals are independent of the right-hand side of the library's utility table.
private theorem labeledOffers :
    ((menuOutcome .lottery .left).alloc .first, (menuOutcome .lottery .left).alloc .second,
      (menuOutcome .lottery .left).payment) = (1 / 2, 0, 1 / 2) ∧
    ((menuOutcome .lottery .right).alloc .first, (menuOutcome .lottery .right).alloc .second,
      (menuOutcome .lottery .right).payment) = (0, 1, 2) := by
  norm_num [menuOutcome, gets, charge, indicator, coinMean]

private def utilities (t : BuyerType) : ℝ × ℝ × ℝ × ℝ :=
  (utility t (menuOutcome .lottery .outside), utility t (menuOutcome .lottery .left),
    utility t (menuOutcome .lottery .right), utility t (menuOutcome .lottery .bundle))

/-- 12A. Verify ordered delivery and payments, then independently expand all three utility rows. -/
theorem w12_calculation :
    ((menuOutcome .lottery .left).alloc .first, (menuOutcome .lottery .left).alloc .second,
      (menuOutcome .lottery .left).payment) = (1 / 2, 0, 1 / 2) ∧
    ((menuOutcome .lottery .right).alloc .first, (menuOutcome .lottery .right).alloc .second,
      (menuOutcome .lottery .right).payment) = (0, 1, 2) ∧
    utilities .left = (0, 1 / 2, -2, -3) ∧ utilities .right = (0, -1 / 2, 0, -3) ∧
    utilities .high = (0, 1, 1, 1) ∧ revenue (menuRule .lottery) = 25 / 8 := by
  exact ⟨labeledOffers.1, labeledOffers.2, by norm_num [utilities, utility, value, menuOutcome,
    gets, charge, indicator, coinMean], by norm_num [utilities, utility, value, menuOutcome,
    gets, charge, indicator, coinMean], by norm_num [utilities, utility, value, menuOutcome,
    gets, charge, indicator, coinMean], lottery_revenue⟩

/-- 12B. Verify realized capacity and IR, expected DSIC, and both revenue contributions. -/
theorem w12_derivation :
    (∀ t s coin j, ¬ ((physical t s coin).1 j = some Bidder.first ∧
      (physical t s coin).1 j = some Bidder.second)) ∧
    (∀ t s coin i, 0 ≤ physicalUtility i (match i with
      | .first => t | .second => s) (physical t s coin)) ∧
    IsDominantStrategyIncentiveCompatible expectedUtility physicalRule ∧
    average (fun t ↦ coinMean (leftoverCount t)) = 5 / 8 ∧
    physicalRevenue = 25 / 8 + 5 / 1024 ∧ physicalRevenue = 3205 / 1024 := by
  exact ⟨physical_no_double, physical_realized_ir, physical_dsic, mean_leftoverCount,
    by rw [physical_revenue]; norm_num, physical_revenue⟩

/-- 12C. The lottery beats posted prices but does not dominate deterministic mechanisms. -/
theorem w12_counterexample : Feasible (menuRule .deterministic) ∧
    Truthful (menuRule .deterministic) ∧ IndividuallyRational (menuRule .deterministic) ∧
    3 < revenue (menuRule .lottery) ∧ revenue (menuRule .lottery) < revenue (menuRule .deterministic) :=
  ⟨menu_feasible _, menu_truthful _, menu_ir _, by rw [lottery_revenue]; norm_num,
    by rw [lottery_revenue, deterministic_revenue]; norm_num⟩

/-- 14A. Compare every price in the original law, then replay the bundle at 6 for a high-only law. -/
theorem w14_calculation :
    IsGreatest {r : ℝ | ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ separateRevenue p q = r} 3 ∧
    IsGreatest {r : ℝ | ∃ p : ℝ, 0 ≤ p ∧ bundleRevenue p = r} 3 ∧
    FiniteMonopolyRevenue.postedPayment 6 (value .high .first + value .high .second) = 6 := by
  exact ⟨separate_optimum, bundle_optimum, by norm_num [FiniteMonopolyRevenue.postedPayment, value]⟩

/-- 14B. Bound each entire benchmark class, then compare the common numerical ceiling. -/
theorem w14_derivation (S : Item → ItemAuction) (B : BundleAuction)
    (hS : ∀ j, (S j).DSIC itemBidValue bitValue) (hSI : ∀ j, (S j).IR itemBidValue bitValue)
    (hB : B.DSIC firstBundleValue secondBundleValue)
    (hBI : B.IR firstBundleValue secondBundleValue) :
    separateAuctionRevenue S ≤ 97 / 32 ∧ bundleAuctionRevenue B ≤ 97 / 32 ∧
      srev ≤ 97 / 32 ∧ brev ≤ 97 / 32 ∧ srev < physicalRevenue ∧ brev < physicalRevenue ∧
      97 / 32 < physicalRevenue :=
  ⟨separate_auction_le S hS hSI, bundle_auction_le B hB hBI, srev_le, brev_le,
    srev_lt_physical, brev_lt_physical, by rw [physical_revenue]; norm_num⟩

private def cheaperTie : BuyerType → Entry
  | .left | .high => .left
  | .right => .outside

/-- 14C. Favor lower payment within utility ties: the rule remains truthful but earns 3/8. -/
theorem w14_counterexample :
    let rule := fun t ↦ menuOutcome .lottery (cheaperTie t)
    Truthful rule ∧ IndividuallyRational rule ∧ revenue rule = 3 / 8 ∧
      revenue rule < revenue (menuRule .lottery) := by
  dsimp only
  have hr : revenue (fun t ↦ menuOutcome .lottery (cheaperTie t)) = 3 / 8 := by
    rw [revenue, average_eq]
    norm_num [cheaperTie, menuOutcome, charge, coinMean]
  refine ⟨?_, ?_, hr, by rw [hr, lottery_revenue]; norm_num⟩
  · intro t r
    cases t <;> cases r <;> norm_num [cheaperTie, utility, value, menuOutcome, gets,
      indicator, charge, coinMean]
  · intro t
    cases t <;> norm_num [cheaperTie, utility, value, menuOutcome, gets, indicator, charge, coinMean]

end LabeledCapstone

#print axioms w08_calculation
#print axioms w08_derivation
#print axioms w08_counterexample
#print axioms w11_calculation
#print axioms w11_derivation
#print axioms w11_counterexample
#print axioms w12_calculation
#print axioms w12_derivation
#print axioms w12_counterexample
#print axioms w14_calculation
#print axioms w14_derivation
#print axioms w14_counterexample

end
end AuctionCourse.Capstone
