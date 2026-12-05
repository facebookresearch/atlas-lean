/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGapMenuSize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.LotteryRevenueGapMenuSize

open scoped ENNReal NNReal
open MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
open MathlibExt.GameTheory.MechanismDesign.LotteryRevenueGap

-- The law of the example is a probability measure.
example : e4Law Set.univ = 1 := by
  rw [measure_e4Law MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  have h : ∑ t : BuyerType, ((massNN t : ℝ≥0∞)) = ENNReal.ofReal (∑ t, mass t) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => mass_nonneg t]
    exact Finset.sum_congr rfl fun t _ => (ENNReal.ofReal_coe_nnreal).symm
  rw [h, sum_mass, ENNReal.ofReal_one]

-- The three benchmarks on the example: one entry, deterministic menus, three entries.
example : menuRevenue e4Law 1 = 29 / 9 := menuRevenue_e4Law_one
example : deterministicRevenue e4Law = 10 / 3 := deterministicRevenue_e4Law
example : menuRevenue e4Law 3 = 61 / 18 := menuRevenue_e4Law le_rfl
example : menuRevenue e4Law 100 = 61 / 18 := menuRevenue_e4Law (by norm_num)

-- Hart–Nisan's bound `menuRevenue μ m ≤ m * bundleRevenue μ` holds with room to spare here:
-- `61/18 ≤ 3 * 29/9`.
example : menuRevenue e4Law 3 ≤ 3 * bundleRevenue e4Law := by
  simpa using menuRevenue_le e4Law 3

-- Ordering of the benchmarks: one entry < deterministic < lottery.
example : menuRevenue e4Law 1 < deterministicRevenue e4Law := by
  rw [menuRevenue_e4Law_one, deterministicRevenue_e4Law, ← ofReal_twentyNine_ninths,
    ← ofReal_ten_thirds]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

example : deterministicRevenue e4Law < menuRevenue e4Law 3 :=
  deterministicRevenue_e4Law_lt_menuRevenue le_rfl

-- Boundary: the lower-price tie rule is not an admissible selection. Values `(1, 2)` are
-- indifferent between opting out and half of good 2, so opting out is no `IsChoice`.
example : ¬IsChoice lotteryOffers (toValuation (0, 1)) none := by
  intro h
  have hu : utility (toValuation (0, 1)) Entry.halfSecond.toOffer =
      utility (toValuation (0, 1)) none := by
    rw [utility_toOffer]
    norm_num [utility, entryUtility, value, level, Entry.alloc, Entry.price]
  have hp := (h.2 Entry.halfSecond.toOffer (available_toOffer _)).2 hu
  norm_num [Entry.toOffer, MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price,
    halfSecondOffer] at hp

-- The seller-favored choice from the lottery offers at values `(1, 4)` is the bundle.
example (M : Menu (Fin 2)) (hM : M.offers = lotteryOffers) : menuPay M (0, 2) = 4 := by
  rw [price_select_eq_lotteryPay M hM]
  rfl

-- Boundary: the offer set must be exactly the lottery offers. Adding the bundle at price `0`
-- lets every type take both goods for free, so a superset of the lottery offers earns `0`.
open Classical in
private theorem menuPay_eq_zero_of_free_bundle (M : Menu (Fin 2))
    (hM : M.offers = insert (bundleOffer (ι := Fin 2) 0) lotteryOffers) (t : BuyerType) :
    menuPay M t = 0 := by
  have hc := M.isChoice (toValuation t)
  rw [hM] at hc
  have hfree := (hc.2 (some (bundleOffer 0)) (Finset.mem_insert_self _ _)).1
  unfold menuPay
  cases hs : M.select (toValuation t) with
  | none => simp [MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price]
  | some e =>
    have he := hc.1
    rw [hs] at he hfree
    change e ∈ insert (bundleOffer 0) lotteryOffers at he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp [MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price, bundleOffer]
    · exfalso
      obtain ⟨e', he'⟩ := available_lotteryOffers (c := some e) he
      rw [he', utility_toOffer, utility_toValuation] at hfree
      rcases t with ⟨i, j⟩
      cases e' <;> fin_cases i <;> fin_cases j <;>
        norm_num [entryUtility, value, level, Entry.alloc, Entry.price, allocPair, bundleOffer,
          MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price] at hfree

open Classical in
example (M : Menu (Fin 2)) (hM : M.offers = insert (bundleOffer (ι := Fin 2) 0) lotteryOffers) :
    M.revenue e4Law = 0 := by
  rw [revenue_e4Law_eq, show menuPay M = fun _ => 0 from
    funext (menuPay_eq_zero_of_free_bundle M hM)]
  simp [revenue]

-- Compression on the example. Adding ten bundle offers at prices `10, …, 19`, above every
-- bundle value, to the lottery offers gives a menu of more than nine offers that still earns
-- `61/18`; some menu with at most nine offers earns as much.
open Classical in
private noncomputable def expensiveBundles : Finset (Offer (Fin 2)) :=
  (Finset.range 10).image fun k : ℕ => bundleOffer ((10 + k : ℕ) : ℝ≥0)

open Classical in
private theorem card_expensiveBundles : expensiveBundles.card = 10 := by
  rw [expensiveBundles, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro a b h
  have h' := congrArg Offer.price h
  simp only [bundleOffer] at h'
  have h'' : 10 + a = 10 + b := by exact_mod_cast h'
  omega

-- No type prefers a bundle priced at least `10` to opting out.
private theorem utility_expensive_lt (t : BuyerType) (k : ℕ) :
    utility (toValuation t) (some (bundleOffer ((10 + k : ℕ) : ℝ≥0))) <
      utility (toValuation t) none := by
  rw [utility_toValuation, utility_toValuation]
  rcases t with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [allocPair, value, level, bundleOffer,
      MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price] <;>
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

open Classical in
private theorem menuPay_eq_lotteryPay_of_expensive (M : Menu (Fin 2))
    (hM : M.offers = lotteryOffers ∪ expensiveBundles) (t : BuyerType) :
    menuPay M t = lotteryPay t := by
  have hc := M.isChoice (toValuation t)
  rw [hM] at hc
  -- The selection is never an expensive bundle, so it is a choice from the lottery offers.
  have hlot : IsChoice lotteryOffers (toValuation t) (M.select (toValuation t)) := by
    refine hc.mono Finset.subset_union_left ?_
    have he := hc.1
    have hnone := (hc.2 none trivial).1
    cases hs : M.select (toValuation t) with
    | none => trivial
    | some e =>
      rw [hs] at he hnone
      change e ∈ lotteryOffers ∪ expensiveBundles at he
      rcases Finset.mem_union.mp he with he | he
      · exact he
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
        exact absurd hnone (not_le.mpr (utility_expensive_lt t k))
  obtain ⟨e, he⟩ := available_lotteryOffers hlot.1
  have hmax (e' : Entry) : entryUtility t e' ≤ entryUtility t e := by
    have := (hlot.2 e'.toOffer (available_toOffer e')).1
    rwa [he, utility_toOffer, utility_toOffer] at this
  have htie (e' : Entry) (h : entryUtility t e' = entryUtility t e) : e'.price ≤ e.price := by
    have := (hlot.2 e'.toOffer (available_toOffer e')).2
    rw [he, utility_toOffer, utility_toOffer] at this
    have hp' : (MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price e'.toOffer : ℝ) ≤
        MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price e.toOffer := by
      exact_mod_cast this h
    rwa [price_toOffer, price_toOffer] at hp'
  rw [menuPay, he, price_toOffer, eq_choice t e hmax htie, lotteryPay]

open Classical in
example : ∃ M : Menu (Fin 2), 9 < M.offers.card ∧ M.revenue e4Law = 61 / 18 ∧
    ∃ N : Menu (Fin 2), N.offers.card ≤ 9 ∧ N.revenue e4Law = 61 / 18 := by
  obtain ⟨M, hM⟩ := exists_menu_with_offers (lotteryOffers ∪ expensiveBundles)
  have hrev : M.revenue e4Law = 61 / 18 := by
    rw [revenue_e4Law_eq, show menuPay M = lotteryPay from
      funext (menuPay_eq_lotteryPay_of_expensive M hM), lottery_revenue, ofReal_sixtyOne_eighteen]
  obtain ⟨N, hN, hr⟩ := exists_menu_card_le_nine M
  refine ⟨M, ?_, hrev, N, hN, hr.trans hrev⟩
  rw [hM]
  calc 9 < expensiveBundles.card := by rw [card_expensiveBundles]; norm_num
    _ ≤ (lotteryOffers ∪ expensiveBundles).card := Finset.card_le_card Finset.subset_union_right

-- Boundary: `menuRevenue` is a maximum over menus within the budget, not the revenue of every
-- menu within it. The four offers of the free-bundle menu above earn `0`, and posting the
-- bundle at price `0` is a one-entry deterministic menu earning `0`.
example : (postedBundle (ι := Fin 2) 0).revenue e4Law = 0 := by
  rw [postedBundle_revenue, postedRevenue]
  simp

-- The separate-sale selector on all four branches. Types are value levels `(i, j)`, with
-- levels `0, 1, 2` meaning values `1, 2, 4`.
example : separateChoice (0, 0) = none := rfl
example : separateChoice (1, 0) = some firstGoodOffer ∧
    separateChoice (2, 0) = some firstGoodOffer :=
  ⟨rfl, rfl⟩
example : separateChoice (0, 1) = some secondGoodOffer ∧
    separateChoice (0, 2) = some secondGoodOffer :=
  ⟨rfl, rfl⟩
example : separateChoice (1, 1) = some (bundleOffer 4) ∧
    separateChoice (1, 2) = some (bundleOffer 4) ∧
    separateChoice (2, 1) = some (bundleOffer 4) ∧
    separateChoice (2, 2) = some (bundleOffer 4) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Seller-favored ties at the posted prices. Values `(2, 1)`: opting out and good 1 at `2` both
-- give utility `0`, and only the paid offer is a choice.
example :
    utility (toValuation (1, 0)) none = utility (toValuation (1, 0)) (some firstGoodOffer) := by
  rw [utility_toValuation, utility_toValuation]
  norm_num [allocPair, value, level, firstGoodOffer,
    MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price]

example : ¬IsChoice separateOffers (toValuation (1, 0)) none := by
  intro h
  have hu : utility (toValuation (1, 0)) (some firstGoodOffer) =
      utility (toValuation (1, 0)) none := by
    rw [utility_toValuation, utility_toValuation]
    norm_num [allocPair, value, level, firstGoodOffer,
      MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price]
  have hp := (h.2 (some firstGoodOffer) (by classical simp [Available, separateOffers])).2 hu
  norm_num [firstGoodOffer, MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price] at hp

-- Values `(2, 2)`: all four alternatives give utility `0`; the bundle at `4` is chosen, and good 1
-- alone at `2` is not a choice.
example : utility (toValuation (1, 1)) none = 0 ∧
    utility (toValuation (1, 1)) (some firstGoodOffer) = 0 ∧
    utility (toValuation (1, 1)) (some secondGoodOffer) = 0 ∧
    utility (toValuation (1, 1)) (some (bundleOffer 4)) = 0 := by
  simp only [utility_toValuation]
  norm_num [allocPair, value, level, firstGoodOffer, secondGoodOffer, bundleOffer,
    MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price]

example : ¬IsChoice separateOffers (toValuation (1, 1)) (some firstGoodOffer) := by
  intro h
  have hu : utility (toValuation (1, 1)) (some (bundleOffer 4)) =
      utility (toValuation (1, 1)) (some firstGoodOffer) := by
    rw [utility_toValuation, utility_toValuation]
    norm_num [allocPair, value, level, firstGoodOffer, bundleOffer,
      MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price]
  have hp := (h.2 (some (bundleOffer 4)) (by classical simp [Available, separateOffers])).2 hu
  norm_num [firstGoodOffer, bundleOffer,
    MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price] at hp

-- Values `(4, 2)`: good 1 alone and the bundle both give utility `2`; the bundle is chosen.
example : utility (toValuation (2, 1)) (some firstGoodOffer) = 2 ∧
    utility (toValuation (2, 1)) (some (bundleOffer 4)) = 2 := by
  simp only [utility_toValuation]
  norm_num [allocPair, value, level, firstGoodOffer, bundleOffer,
    MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price]

example : IsChoice separateOffers (toValuation (2, 1)) (some (bundleOffer 4)) :=
  isChoice_separateChoice (2, 1)

example : ¬IsChoice separateOffers (toValuation (2, 1)) (some firstGoodOffer) := by
  intro h
  have hu : utility (toValuation (2, 1)) (some (bundleOffer 4)) =
      utility (toValuation (2, 1)) (some firstGoodOffer) := by
    rw [utility_toValuation, utility_toValuation]
    norm_num [allocPair, value, level, firstGoodOffer, bundleOffer,
      MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price]
  have hp := (h.2 (some (bundleOffer 4)) (by classical simp [Available, separateOffers])).2 hu
  norm_num [firstGoodOffer, bundleOffer,
    MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue.price] at hp

-- Every menu with exactly the separate-sale offers earns `10/3`.
example (M : Menu (Fin 2)) (hM : M.offers = separateOffers) : M.revenue e4Law = 10 / 3 :=
  revenue_e4Law_of_offers_eq_separate M hM

end MathlibExtTest.GameTheory.MechanismDesign.LotteryRevenueGapMenuSize
