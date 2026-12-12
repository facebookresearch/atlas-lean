/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic
public import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple

/-!
# Seller-favored choice from a finite menu

A buyer chooses one offered entry, first by utility, then by the payment to the seller.
The greatest label resolves the remaining ties. Outcomes can themselves be lotteries:
`value` then gives expected value and `price` expected payment. No claim of truthfulness
conditional on the internal lottery draw is made.

* Hart and Nisan, *Approximate Revenue Maximization with Multiple Items*, arXiv:1204.1846v2,
  §1, footnote 3 (seller-favored ties).
* Hart and Nisan, *Selling Multiple Correlated Goods: Revenue Maximization and Menu-Size
  Complexity*, JET 183 (2019), §3.2 (menu and menu size).
* Nisan, *Introduction to Mechanism Design*, in *Algorithmic Game Theory* (2007), §9.5.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteMenu

variable {E : Type*} [LinearOrder E]

/-- Lexicographic key used by the menu: utility, seller payment, then label. -/
def score (utility price : E → ℝ) (e : E) : ℝ ×ₗ ℝ ×ₗ E :=
  toLex (utility e, toLex (price e, e))

/-- The selected label maximizes utility, then price, then the label itself. The order on
labels matters only for entries whose utilities and prices coincide. -/
noncomputable def select (offers : Finset E) (hne : offers.Nonempty) (utility price : E → ℝ) : E :=
  (offers.exists_max_image (score utility price) hne).choose

/-- The selected label is actually offered. -/
theorem select_mem (offers : Finset E) (hne : offers.Nonempty) (u p : E → ℝ) :
    select offers hne u p ∈ offers :=
  (offers.exists_max_image (score u p) hne).choose_spec.1

private theorem score_le_select (offers : Finset E) (hne : offers.Nonempty) (u p : E → ℝ)
    {e : E} (he : e ∈ offers) : score u p e ≤ score u p (select offers hne u p) :=
  (offers.exists_max_image (score u p) hne).choose_spec.2 e he

/-- The selected entry maximizes the supplied utility over all offered entries. -/
theorem utility_le_select (offers : Finset E) (hne : offers.Nonempty) (u p : E → ℝ)
    {e : E} (he : e ∈ offers) : u e ≤ u (select offers hne u p) :=
  (Prod.Lex.toLex_le_toLex'.1 (score_le_select offers hne u p he)).1

/-- Among entries attaining the chosen utility the selected one has greatest payment. -/
theorem payment_le_select_of_utility_eq (offers : Finset E) (hne : offers.Nonempty) (u p : E → ℝ)
    {e : E} (he : e ∈ offers) (hu : u e = u (select offers hne u p)) :
    p e ≤ p (select offers hne u p) := by
  have h := (Prod.Lex.toLex_le_toLex'.1 (score_le_select offers hne u p he)).2 hu
  exact (Prod.Lex.toLex_le_toLex'.1 h).1

/-- Membership and the three priority comparisons characterize the selected entry. -/
theorem select_eq_iff (offers : Finset E) (hne : offers.Nonempty) (u p : E → ℝ) (e : E) :
    select offers hne u p = e ↔ e ∈ offers ∧ ∀ j ∈ offers, score u p j ≤ score u p e := by
  constructor
  · rintro rfl
    exact ⟨select_mem .., fun _ hj ↦ score_le_select offers hne u p hj⟩
  · rintro ⟨he, hj⟩
    have h := le_antisymm (hj _ (select_mem ..)) (score_le_select offers hne u p he)
    exact congrArg (fun k : ℝ ×ₗ ℝ ×ₗ E ↦ (ofLex (ofLex k).2).2) h

variable {T A : Type*}

/-- For one buyer's report, assign the allocation of the offered entry with greatest reported
value minus price and charge its price. Break ties by greatest price, then by greatest label.
For lottery entries, value and price are expectations. -/
noncomputable def direct (offers : Finset E) (hne : offers.Nonempty) (allocation : E → A)
    (price : E → ℝ) (value : T → A → ℝ) (report : Unit → T) : A × (Unit → ℝ) :=
  let e := select offers hne (fun j ↦ value (report ()) (allocation j) - price j) price
  (allocation e, fun _ ↦ price e)

/-- Truthful reporting implements the finite menu in dominant strategies, evaluated at
expected value and expected payment when entries are lotteries. -/
theorem direct_isDominantStrategyIncentiveCompatible (offers : Finset E) (hne : offers.Nonempty)
    (allocation : E → A) (price : E → ℝ) (value : T → A → ℝ) :
    IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility (fun _ : Unit ↦ value))
      (direct offers hne allocation price value) := by
  rintro ⟨⟩ θ w
  let u (t : T) (j : E) := value t (allocation j) - price j
  simpa only [Taxation.quasilinearUtility, direct, Function.update_self, u] using
    utility_le_select offers hne (u (θ ())) price (select_mem offers hne (u w) price)

/-- There are prices on allocations such that every report pays the price of its assigned
allocation. That allocation maximizes the reporting type's value minus price among all
allocations obtainable by a report. -/
theorem direct_hasTaxationMenus (offers : Finset E) (hne : offers.Nonempty) (allocation : E → A)
    (price : E → ℝ) (value : T → A → ℝ) :
    Taxation.HasTaxationMenus (fun _ : Unit ↦ value)
      (fun θ ↦ (direct offers hne allocation price value θ).1)
      (fun θ ↦ (direct offers hne allocation price value θ).2) :=
  Taxation.taxationPrinciple_iff.mp
    (direct_isDominantStrategyIncentiveCompatible offers hne allocation price value)

/-- If any offered entry gives a type nonnegative utility, that type's utility from the direct
mechanism is nonnegative. In particular, a free, zero-value opt-out suffices. -/
theorem direct_utility_nonneg (offers : Finset E) (hne : offers.Nonempty) (allocation : E → A)
    (price : E → ℝ) (value : T → A → ℝ) (θ : Unit → T) {out : E} (ho : out ∈ offers)
    (hout : 0 ≤ value (θ ()) (allocation out) - price out) :
    0 ≤ Taxation.quasilinearUtility (fun _ : Unit ↦ value) () (θ ())
      (direct offers hne allocation price value θ) := by
  simpa only [Taxation.quasilinearUtility, direct] using
    hout.trans (utility_le_select offers hne
      (fun j ↦ value (θ ()) (allocation j) - price j) price ho)

end MathlibExt.GameTheory.MechanismDesign.FiniteMenu
