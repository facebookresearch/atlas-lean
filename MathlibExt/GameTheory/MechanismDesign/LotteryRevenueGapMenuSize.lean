/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap
public import MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The two-good lottery example in the menu-size framework

`LotteryRevenueGap` works with direct mechanisms on the nine types of the two-good example.
`MenuSizeRevenue` works with menus of offers, utility-maximizing measurable selections that
break ties by the highest price, and suprema of expected revenue over a law on valuations.
This file connects them on the law `e4Law` of the example.

* Every menu earns at most `61/18` on `e4Law` (`revenue_e4Law_le`), and every menu whose
  offers are all deterministic at most `10/3` (`revenue_e4Law_le_of_isDeterministic`):
  restricted to the nine types, a menu is an incentive compatible, individually rational,
  feasible direct mechanism, so the certificates of `LotteryRevenueGap` apply.
* Every menu whose offers are exactly the three offers of the lottery menu (opting out is
  always available besides) earns exactly `61/18` (`revenue_e4Law_of_offers_eq`), whatever
  residual tie rule its selection uses. A larger offer set need not: a cheap extra offer can
  take the buyers away from the lottery's offers (see the tests). So the maximum revenue over
  menus with at most `m` non-outside offers is `menuRevenue e4Law m = 61/18` for every `m ≥ 3`
  (`menuRevenue_e4Law`), and the maximum over deterministic menus is
  `deterministicRevenue e4Law = 10/3 < 61/18` (`deterministicRevenue_e4Law`), attained by
  selling each good separately at `2`. These are maxima: particular menus of any size,
  deterministic ones included, can earn less.
* On this law, the maximum expected revenue from a posted bundle price is `29/9`, attained at
  price `4` (`bundleRevenue_e4Law`), and so is the maximum over menus with at most one
  non-outside offer (`menuRevenue_e4Law_one`), as Hart–Nisan's Proposition 3.1(i) predicts.
* On this nine-point law, for every menu some menu with at most nine non-outside offers earns
  the same revenue (`exists_menu_card_le_nine`, an instance of `Menu.exists_compress_of_ae_mem`;
  not a bound uniform over laws).

## References

* S. Hart and P. J. Reny, "Maximal revenue with multiple goods: Nonmonotonicity and other
  observations", *Theoretical Economics* 10 (2015), §3.2, Example 4.
* S. Hart and N. Nisan, "Selling multiple correlated goods: Revenue maximization and menu-size
  complexity", *J. Econom. Theory* 183 (2019), §3.3, Proposition 3.1.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap

open MenuSizeRevenue

/-- The value of a level as a nonnegative real. -/
def levelNN : Fin 3 → ℝ≥0
  | 0 => 1
  | 1 => 2
  | 2 => 4

theorem coe_levelNN (a : Fin 3) : (levelNN a : ℝ) = level a := by
  fin_cases a <;> simp [levelNN, level]

/-- The probability of a type as a nonnegative real. -/
noncomputable def massNN (t : BuyerType) : ℝ≥0 := ⟨mass t, mass_nonneg t⟩

theorem coe_massNN (t : BuyerType) : (massNN t : ℝ) = mass t := rfl

/-- The values of a type, as a valuation of the two goods. -/
def toValuation (t : BuyerType) : Valuation (Fin 2) := ![levelNN t.1, levelNN t.2]

/-- The law of the example on valuations: the nine value vectors with their product
probabilities. -/
noncomputable def e4Law : Measure (Valuation (Fin 2)) :=
  ∑ t : BuyerType, (massNN t : ℝ≥0∞) • Measure.dirac (toValuation t)

theorem lintegral_e4Law (f : Valuation (Fin 2) → ℝ≥0∞) :
    ∫⁻ v, f v ∂e4Law = ∑ t, (massNN t : ℝ≥0∞) * f (toValuation t) := by
  rw [e4Law, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The marginal allocation probabilities of an alternative, zero for opting out. -/
def allocPair : Option (Offer (Fin 2)) → ℝ × ℝ
  | none => (0, 0)
  | some e => ((e.allocation 0 : ℝ), (e.allocation 1 : ℝ))

/-- The menu-size utility of an alternative at a type's valuation is the type's value minus
the price. -/
theorem utility_toValuation (t : BuyerType) (c : Option (Offer (Fin 2))) :
    utility (toValuation t) c = value t (allocPair c) - (price c : ℝ) := by
  cases c with
  | none => simp [utility, allocPair, value, price]
  | some e =>
    simp only [utility, allocPair, value, price, toValuation, Fin.sum_univ_two,
      NNReal.coe_add, NNReal.coe_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      coe_levelNN]
    ring

/-- The direct mechanism that a menu induces on the nine types: allocation. -/
noncomputable def menuAlloc (M : Menu (Fin 2)) (t : BuyerType) : ℝ × ℝ :=
  allocPair (M.select (toValuation t))

/-- The direct mechanism that a menu induces on the nine types: payment. -/
noncomputable def menuPay (M : Menu (Fin 2)) (t : BuyerType) : ℝ :=
  price (M.select (toValuation t))

theorem menu_isTruthful (M : Menu (Fin 2)) : IsTruthful (menuAlloc M) (menuPay M) := by
  refine isTruthful_iff.mpr fun t s => ?_
  have h := ((M.isChoice (toValuation t)).2 (M.select (toValuation s))
    (M.isChoice (toValuation s)).1).1
  rwa [utility_toValuation, utility_toValuation] at h

theorem menu_isIndividuallyRational (M : Menu (Fin 2)) :
    IsIndividuallyRational (menuAlloc M) (menuPay M) := by
  intro t
  have h := ((M.isChoice (toValuation t)).2 none trivial).1
  have h0 : value t (allocPair none) - (price (none : Option (Offer (Fin 2))) : ℝ) = 0 := by
    simp [allocPair, value, price]
  rw [utility_toValuation, utility_toValuation, h0] at h
  exact h

theorem menu_isFeasible (M : Menu (Fin 2)) : IsFeasible (menuAlloc M) := by
  intro t
  simp only [menuAlloc]
  cases M.select (toValuation t) with
  | none => simp [allocPair]
  | some e =>
    simp only [allocPair, NNReal.coe_nonneg, true_and]
    exact ⟨by exact_mod_cast e.allocation_le_one 0, by exact_mod_cast e.allocation_le_one 1⟩

theorem menu_isDeterministic (M : Menu (Fin 2)) (hM : M.IsDeterministic) :
    IsDeterministic (menuAlloc M) := by
  intro t
  have hc := (M.isChoice (toValuation t)).1
  simp only [menuAlloc]
  cases hs : M.select (toValuation t) with
  | none => simp [allocPair]
  | some e =>
    rw [hs] at hc
    have h0 := hM e hc 0
    have h1 := hM e hc 1
    simp only [allocPair]
    constructor
    · rcases h0 with h | h <;> simp [h]
    · rcases h1 with h | h <;> simp [h]

/-- A menu's expected revenue on `e4Law` is the expected payment of its induced direct
mechanism. -/
theorem revenue_e4Law_eq (M : Menu (Fin 2)) :
    M.revenue e4Law = ENNReal.ofReal (revenue (menuPay M)) := by
  rw [Menu.revenue, lintegral_e4Law, revenue,
    ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (mass_nonneg t) (by simp [menuPay])]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ENNReal.ofReal_mul (mass_nonneg t), ← coe_massNN, menuPay, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

theorem ofReal_sixtyOne_eighteen : ENNReal.ofReal (61 / 18) = 61 / 18 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem ofReal_ten_thirds : ENNReal.ofReal (10 / 3) = 10 / 3 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Every menu earns at most `61/18` on the law of the example. -/
theorem revenue_e4Law_le (M : Menu (Fin 2)) : M.revenue e4Law ≤ 61 / 18 := by
  rw [revenue_e4Law_eq M, ← ofReal_sixtyOne_eighteen]
  exact ENNReal.ofReal_le_ofReal (revenue_le_of_isTruthful (menu_isTruthful M)
    (menu_isIndividuallyRational M) (menu_isFeasible M))

/-- Every menu of deterministic offers earns at most `10/3` on the law of the example. -/
theorem revenue_e4Law_le_of_isDeterministic (M : Menu (Fin 2)) (hM : M.IsDeterministic) :
    M.revenue e4Law ≤ 10 / 3 := by
  rw [revenue_e4Law_eq M, ← ofReal_ten_thirds]
  exact ENNReal.ofReal_le_ofReal (revenue_le_of_isDeterministic (menu_isTruthful M)
    (menu_isIndividuallyRational M) (menu_isDeterministic M hM))

theorem menuRevenue_e4Law_le (m : ℕ) : menuRevenue e4Law m ≤ 61 / 18 :=
  iSup₂_le fun M _ => revenue_e4Law_le M

theorem deterministicRevenue_e4Law_le : deterministicRevenue e4Law ≤ 10 / 3 :=
  iSup₂_le fun M hM => revenue_e4Law_le_of_isDeterministic M hM

/-! ### The lottery menu as a menu of offers -/

/-- Good 1 with probability `1/2` for price `1`. -/
noncomputable def halfFirstOffer : Offer (Fin 2) :=
  ⟨![1 / 2, 0], fun i => by fin_cases i <;> norm_num, 1⟩

/-- Good 2 with probability `1/2` for price `1`. -/
noncomputable def halfSecondOffer : Offer (Fin 2) :=
  ⟨![0, 1 / 2], fun i => by fin_cases i <;> norm_num, 1⟩

/-- The menu entry as an alternative of the menu-size framework. -/
noncomputable def Entry.toOffer : Entry → Option (Offer (Fin 2))
  | .optOut => none
  | .halfFirst => some halfFirstOffer
  | .halfSecond => some halfSecondOffer
  | .bundle => some (bundleOffer 4)

/-- The three offers of the lottery menu. -/
noncomputable def lotteryOffers : Finset (Offer (Fin 2)) := by
  classical exact {halfFirstOffer, halfSecondOffer, bundleOffer 4}

theorem lotteryOffers_card_le : lotteryOffers.card ≤ 3 := by
  classical
  unfold lotteryOffers
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

theorem allocPair_toOffer (e : Entry) : allocPair e.toOffer = e.alloc := by
  cases e <;> simp [Entry.toOffer, allocPair, Entry.alloc, halfFirstOffer, halfSecondOffer,
    bundleOffer]

theorem price_toOffer (e : Entry) : (price e.toOffer : ℝ) = e.price := by
  cases e <;> simp [Entry.toOffer, price, Entry.price, halfFirstOffer, halfSecondOffer,
    bundleOffer]

theorem utility_toOffer (t : BuyerType) (e : Entry) :
    utility (toValuation t) e.toOffer = entryUtility t e := by
  rw [utility_toValuation, allocPair_toOffer, price_toOffer, entryUtility]

theorem available_lotteryOffers {c : Option (Offer (Fin 2))} (h : Available lotteryOffers c) :
    ∃ e : Entry, c = e.toOffer := by
  classical
  cases c with
  | none => exact ⟨.optOut, rfl⟩
  | some d =>
    change d ∈ lotteryOffers at h
    simp only [lotteryOffers, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨.halfFirst, rfl⟩
    · exact ⟨.halfSecond, rfl⟩
    · exact ⟨.bundle, rfl⟩

theorem available_toOffer (e : Entry) : Available lotteryOffers e.toOffer := by
  classical
  cases e <;> simp [Entry.toOffer, Available, lotteryOffers]

/-- If a menu's offers are exactly the lottery menu's three offers, every admissible selection
charges each of the nine types the price of the entry that `choice` assigns. -/
theorem price_select_eq_lotteryPay (M : Menu (Fin 2)) (hM : M.offers = lotteryOffers)
    (t : BuyerType) : menuPay M t = lotteryPay t := by
  have hc := M.isChoice (toValuation t)
  rw [hM] at hc
  obtain ⟨e, he⟩ := available_lotteryOffers hc.1
  have hmax (e' : Entry) : entryUtility t e' ≤ entryUtility t e := by
    have := (hc.2 e'.toOffer (available_toOffer e')).1
    rwa [he, utility_toOffer, utility_toOffer] at this
  have htie (e' : Entry) (h : entryUtility t e' = entryUtility t e) : e'.price ≤ e.price := by
    have := (hc.2 e'.toOffer (available_toOffer e')).2
    rw [he, utility_toOffer, utility_toOffer] at this
    have hp := this h
    have hp' : (price e'.toOffer : ℝ) ≤ price e.toOffer := by exact_mod_cast hp
    rwa [price_toOffer, price_toOffer] at hp'
  have hce := eq_choice t e hmax htie
  rw [menuPay, he, price_toOffer, hce, lotteryPay]

/-- Every menu whose offers are exactly the lottery menu's three offers earns `61/18` on the
law of the example, whatever residual tie rule its selection uses. -/
theorem revenue_e4Law_of_offers_eq (M : Menu (Fin 2)) (hM : M.offers = lotteryOffers) :
    M.revenue e4Law = 61 / 18 := by
  have hpay : menuPay M = lotteryPay := funext (price_select_eq_lotteryPay M hM)
  rw [revenue_e4Law_eq M, hpay, lottery_revenue, ofReal_sixtyOne_eighteen]

/-- With a budget of at least three non-outside offers, the maximum menu revenue on the law of
the example is its optimum `61/18`. -/
theorem menuRevenue_e4Law {m : ℕ} (hm : 3 ≤ m) : menuRevenue e4Law m = 61 / 18 := by
  refine le_antisymm (menuRevenue_e4Law_le m) ?_
  obtain ⟨M, hM⟩ := exists_menu_with_offers lotteryOffers
  exact le_iSup₂_of_le (f := fun (N : Menu (Fin 2)) (_ : N.offers.card ≤ m) => N.revenue e4Law)
    M (hM ▸ lotteryOffers_card_le.trans hm) (revenue_e4Law_of_offers_eq M hM).ge

/-- On the law of the example, the maximum over deterministic menus of any size is below the
maximum with a budget of three non-outside offers. -/
theorem deterministicRevenue_e4Law_lt_menuRevenue {m : ℕ} (hm : 3 ≤ m) :
    deterministicRevenue e4Law < menuRevenue e4Law m := by
  rw [menuRevenue_e4Law hm]
  refine deterministicRevenue_e4Law_le.trans_lt ?_
  rw [← ofReal_ten_thirds, ← ofReal_sixtyOne_eighteen]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-! ### One entry and the finite-support compression on the example -/

theorem measure_e4Law {S : Set (Valuation (Fin 2))} (hS : MeasurableSet S) :
    e4Law S = ∑ t, (massNN t : ℝ≥0∞) * S.indicator 1 (toValuation t) := by
  rw [← lintegral_indicator_one hS, lintegral_e4Law]

theorem bundleValue_toValuation (t : BuyerType) :
    bundleValue (toValuation t) = levelNN t.1 + levelNN t.2 := by
  simp [bundleValue, toValuation, Fin.sum_univ_two]

/-- Posting the bundle at price `t` on the law of the example: the expected payment of the
induced direct mechanism. -/
theorem postedRevenue_e4Law (t : ℝ≥0) : postedRevenue e4Law t =
    ENNReal.ofReal (revenue fun s => if t ≤ levelNN s.1 + levelNN s.2 then (t : ℝ) else 0) := by
  rw [← postedBundle_revenue, revenue_e4Law_eq]
  congr 2
  funext s
  simp only [menuPay, postedBundle, bundleValue_toValuation]
  split_ifs <;> simp [price, bundleOffer]

theorem ofReal_twentyNine_ninths : ENNReal.ofReal (29 / 9) = 29 / 9 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Every posted bundle price earns at most `29/9` on the law of the example. -/
theorem postedRevenue_e4Law_le (t : ℝ≥0) : postedRevenue e4Law t ≤ 29 / 9 := by
  rw [postedRevenue_e4Law, ← ofReal_twentyNine_ninths]
  apply ENNReal.ofReal_le_ofReal
  rw [revenue_eq]
  simp only [levelNN, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat]
  norm_num only
  split_ifs <;> linarith

/-- On the nine-type product law of the example, posting the bundle at price `4` earns `29/9`. -/
theorem postedRevenue_e4Law_four : postedRevenue e4Law 4 = 29 / 9 := by
  rw [postedRevenue_e4Law, ← ofReal_twentyNine_ninths, revenue_eq]
  congr 1
  simp only [levelNN]
  norm_num

/-- On the nine-type product law of the example, the maximum expected revenue from a posted
bundle price is `29/9`: no price earns more, and price `4` earns `29/9`. -/
theorem bundleRevenue_e4Law : bundleRevenue e4Law = 29 / 9 :=
  le_antisymm (iSup_le postedRevenue_e4Law_le) (le_iSup_of_le 4 postedRevenue_e4Law_four.ge)

/-- On the nine-type product law of the example, the maximum revenue over menus with at most one
non-outside offer is `29/9`, the bundle benchmark (Hart–Nisan, Proposition 3.1(i)). -/
theorem menuRevenue_e4Law_one : menuRevenue e4Law 1 = 29 / 9 :=
  (menuRevenue_one e4Law).trans bundleRevenue_e4Law

/-- For every menu, some menu with at most nine non-outside offers earns the same revenue on the
law of the example. -/
theorem exists_menu_card_le_nine (M : Menu (Fin 2)) :
    ∃ N : Menu (Fin 2), N.offers.card ≤ 9 ∧ N.revenue e4Law = M.revenue e4Law := by
  classical
  obtain ⟨N, hN, hr⟩ := M.exists_compress_of_ae_mem e4Law (Finset.univ.image toValuation) (by
    rw [ae_iff]
    have hS : MeasurableSet {v : Valuation (Fin 2) | v ∉ Finset.univ.image toValuation} :=
      (Finset.univ.image toValuation).finite_toSet.measurableSet.compl
    rw [measure_e4Law hS]
    simp)
  exact ⟨N, hN.trans (Finset.card_image_le.trans (by simp)), hr⟩

/-! ### Deterministic menus: selling separately at `2` -/

/- Two choices from the same offers at the same valuation charge the same price. A general fact
about `IsChoice`, kept private here so that it can move to `MenuSizeRevenue` later. -/
private theorem price_eq_of_isChoice {ι : Type*} [Fintype ι] {S : Finset (Offer ι)}
    {v : Valuation ι} {c d : Option (Offer ι)} (hc : IsChoice S v c) (hd : IsChoice S v d) :
    price c = price d := by
  have hu : utility v c = utility v d := le_antisymm (hd.2 c hc.1).1 (hc.2 d hd.1).1
  exact le_antisymm ((hd.2 c hc.1).2 hu) ((hc.2 d hd.1).2 hu.symm)

/-- Good 1 alone for price `2`. -/
noncomputable def firstGoodOffer : Offer (Fin 2) :=
  ⟨![1, 0], fun i => by fin_cases i <;> norm_num, 2⟩

/-- Good 2 alone for price `2`. -/
noncomputable def secondGoodOffer : Offer (Fin 2) :=
  ⟨![0, 1], fun i => by fin_cases i <;> norm_num, 2⟩

/-- Each good at `2` and the bundle at `4`: selling separately at price `2`. -/
noncomputable def separateOffers : Finset (Offer (Fin 2)) := by
  classical exact {firstGoodOffer, secondGoodOffer, bundleOffer 4}

/-- The alternative each type chooses from `separateOffers`. -/
noncomputable def separateChoice : BuyerType → Option (Offer (Fin 2))
  | (0, 0) => none
  | (1, 0) | (2, 0) => some firstGoodOffer
  | (0, 1) | (0, 2) => some secondGoodOffer
  | _ => some (bundleOffer 4)

theorem isChoice_separateChoice (t : BuyerType) :
    IsChoice separateOffers (toValuation t) (separateChoice t) := by
  classical
  refine ⟨?_, fun d hd => ?_⟩
  · rcases t with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [separateChoice, Available, separateOffers]
  · have hd' : d = none ∨ d = some firstGoodOffer ∨ d = some secondGoodOffer ∨
        d = some (bundleOffer 4) := by
      cases d with
      | none => exact Or.inl rfl
      | some d =>
        change d ∈ separateOffers at hd
        simp only [separateOffers, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;> simp
    rw [utility_toValuation, utility_toValuation]
    rcases t with ⟨i, j⟩
    rcases hd' with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      norm_num [separateChoice, allocPair, value, level, price, firstGoodOffer, secondGoodOffer,
        bundleOffer]

theorem separateOffers_isDeterministic (M : Menu (Fin 2)) (hM : M.offers = separateOffers) :
    M.IsDeterministic := by
  classical
  intro e he i
  rw [hM] at he
  simp only [separateOffers, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> fin_cases i <;>
    simp [firstGoodOffer, secondGoodOffer, bundleOffer]

/-- Every menu whose offers are exactly the separate-sale offers earns `10/3` on the law of the
example. -/
theorem revenue_e4Law_of_offers_eq_separate (M : Menu (Fin 2)) (hM : M.offers = separateOffers) :
    M.revenue e4Law = 10 / 3 := by
  have hpay : menuPay M = separatePay := by
    funext t
    have hc := M.isChoice (toValuation t)
    rw [hM] at hc
    rw [menuPay, price_eq_of_isChoice hc (isChoice_separateChoice t)]
    rcases t with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [separateChoice, price, separatePay, soldAtTwo, firstGoodOffer, secondGoodOffer,
        bundleOffer]
  rw [revenue_e4Law_eq M, hpay, separate_revenue, ofReal_ten_thirds]

/-- On the law of the example, the maximum revenue over deterministic menus is `10/3`: each
earns at most `10/3`, and selling separately at `2` attains it. -/
theorem deterministicRevenue_e4Law : deterministicRevenue e4Law = 10 / 3 := by
  refine le_antisymm deterministicRevenue_e4Law_le ?_
  obtain ⟨M, hM⟩ := exists_menu_with_offers separateOffers
  exact le_iSup₂_of_le (f := fun (N : Menu (Fin 2)) (_ : N.IsDeterministic) => N.revenue e4Law)
    M (separateOffers_isDeterministic M hM) (revenue_e4Law_of_offers_eq_separate M hM).ge

end MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap
