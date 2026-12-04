/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two bidders, two types: the second-price auction versus a reserve price

The VCG theorem (`MathlibExt.GameTheory.MechanismDesign.VCG.isIncentiveCompatible_groves`) is
stated for valuations ranging over all real functions on the alternatives. This file first
restricts it to a finite private-type domain: each agent `i` has a type `x : T`, a fixed map
`val i x : A → ℝ` turns types into valuations, and the mechanism is evaluated on type profiles.
The bridge keeps every report: a dominant-strategy statement on the type domain quantifies over
every agent, every type profile and every report `r : T`.

The domain is then specialized to one indivisible item, two buyers and the type set
`{1, 3}`, with independent, equally likely types. Two mechanisms are compared:

* the ordinary second-price auction, obtained as the VCG mechanism with Clarke pivot payments
  and a welfare-maximizing winner rule that breaks ties in favor of buyer `0`;
* the second-price auction with reserve price `r` (the case `r = 3` is the one compared), which
  sells to the highest bidder, buyer `0` first in a tie, only if that bid is at least `r`, at
  the price `max r (other bid)`.

Both mechanisms are dominant-strategy incentive compatible and ex-post individually rational on
the type domain. The ordinary auction has expected revenue `3 / 2` and expected welfare `5 / 2`;
the reserve price `3` has expected revenue `9 / 4` and expected welfare `9 / 4`. The reserve
raises more revenue and the ordinary auction is more efficient, both strictly. Nothing here
claims that the reserve price `3` maximizes revenue among all mechanisms: it is compared with
one benchmark only, and VCG is a welfare benchmark, not a revenue optimum by definition.

## Main results

* `isDSICOn_of_isIncentiveCompatible`, `isDSICOn_groves`: the VCG theorem restricted to a
  finite type domain, with every report kept.
* `secondPrice_eq_vcg`: the ordinary second-price auction is the VCG mechanism with Clarke
  pivot payments on the two-buyer domain.
* `secondPrice_isDSICOn`, `secondPrice_isExPostIROn`: the ordinary auction is DSIC (from the VCG
  theorem) and ex-post IR (from the Clarke pivot lemma).
* `reserve_isDSICOn`, `reserve_isExPostIROn`: the reserve auction is DSIC and ex-post IR for
  every reserve price `r`.
* `payoff_secondPrice`, `payoff_reserve_three`, `expectedSurplus_secondPrice`: profile payoffs;
  the reserve price `3` leaves every buyer a payoff of `0`.
* `expectedRevenue_secondPrice`, `expectedRevenue_reserve_three`, `expectedWelfare_secondPrice`,
  `expectedWelfare_reserve_three`: the values `3 / 2`, `9 / 4`, `5 / 2` and `9 / 4`.
* `revenue_secondPrice_lt_reserve`, `welfare_reserve_lt_secondPrice`: the strict differences.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §9.3.3, Definition 9.16 and Theorem 9.17.
* W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", *J. Finance* 16
  (1961), 8–37.
-/

@[expose] public section

namespace Domains.Economics.MechanismDesign.TwoBidderReserve

open Finset MathlibExt.GameTheory.MechanismDesign

/-! ### Restricting the VCG theorem to a finite type domain -/

section Bridge

variable {ι A T : Type*} [DecidableEq ι]

/-- **Valuations of a type profile.** Agent `i` of type `θ i` has the valuation `val i (θ i)`. -/
def toValuation (val : ι → T → A → ℝ) (θ : ι → T) : ι → A → ℝ := fun i => val i (θ i)

/-- **One report changes one valuation.** Replacing agent `i`'s type by the report `r` replaces
its valuation by `val i r` and leaves the other valuations unchanged. -/
theorem toValuation_update (val : ι → T → A → ℝ) (θ : ι → T) (i : ι) (r : T) :
    toValuation val (Function.update θ i r) =
      Function.update (toValuation val θ) i (val i r) := by
  funext j
  by_cases h : j = i
  · subst h; simp [toValuation]
  · simp [toValuation, Function.update_of_ne h]

/-- **Payoff on a type domain.** The quasi-linear utility of agent `i` of type `θ i` when the
profile `θ` is reported: its value for the chosen alternative minus its payment. -/
def payoff (val : ι → T → A → ℝ) (f : (ι → T) → A) (p : (ι → T) → ι → ℝ) (θ : ι → T) (i : ι) :
    ℝ :=
  val i (θ i) (f θ) - p θ i

/-- **Dominant-strategy incentive compatibility on a type domain.** For every agent `i`, every
type profile `θ` and every report `r : T`, reporting `r` instead of the true type `θ i` does not
raise agent `i`'s quasi-linear utility, whatever the others report. -/
def IsDSICOn (val : ι → T → A → ℝ) (f : (ι → T) → A) (p : (ι → T) → ι → ℝ) : Prop :=
  ∀ (i : ι) (θ : ι → T) (r : T),
    val i (θ i) (f (Function.update θ i r)) - p (Function.update θ i r) i ≤
      val i (θ i) (f θ) - p θ i

/-- **Ex-post individual rationality on a type domain.** At every type profile, every agent
reporting truthfully gets at least its outside utility `0`. -/
def IsExPostIROn (val : ι → T → A → ℝ) (f : (ι → T) → A) (p : (ι → T) → ι → ℝ) : Prop :=
  ∀ (θ : ι → T) (i : ι), 0 ≤ val i (θ i) (f θ) - p θ i

/-- **Restriction to a type domain.** A mechanism that is incentive compatible over all real
valuations stays dominant-strategy incentive compatible when the valuations come from types, for
every report in the type set. -/
theorem isDSICOn_of_isIncentiveCompatible {F : (ι → A → ℝ) → A} {P : (ι → A → ℝ) → ι → ℝ}
    (hF : VCG.IsIncentiveCompatible F P) (val : ι → T → A → ℝ) :
    IsDSICOn val (fun θ => F (toValuation val θ)) (fun θ => P (toValuation val θ)) := by
  intro i θ r
  have h := hF i (toValuation val θ) (val i r)
  rw [← toValuation_update] at h
  exact h

/-- **The VCG theorem on a type domain.** A mechanism choosing a welfare-maximizing alternative
and charging Groves payments with pivot terms independent of the own report is
dominant-strategy incentive compatible on every type domain (Nisan 2007, Theorem 9.17). -/
theorem isDSICOn_groves [Fintype ι] {F : (ι → A → ℝ) → A} {h : ι → (ι → A → ℝ) → ℝ}
    (hF : ∀ v a, VCG.welfare v a ≤ VCG.welfare v (F v)) (hh : VCG.IndependentOfOwn h)
    (val : ι → T → A → ℝ) :
    IsDSICOn val (fun θ => F (toValuation val θ))
      (fun θ => VCG.grovesPayment F h (toValuation val θ)) :=
  isDSICOn_of_isIncentiveCompatible (VCG.isIncentiveCompatible_groves hF hh) val

end Bridge

/-! ### Two buyers with values in `{1, 3}` -/

/-- **A buyer's type.** The value of the item is `1` (low) or `3` (high). -/
inductive Value
  | low
  | high
  deriving DecidableEq

namespace Value

instance : Fintype Value := ⟨{low, high}, fun x => by cases x <;> simp⟩

/-- **The value of a type.** -/
def toReal : Value → ℝ
  | low => 1
  | high => 3

@[simp] theorem toReal_low : low.toReal = 1 := rfl

@[simp] theorem toReal_high : high.toReal = 3 := rfl

/-- **Values are nonnegative.** -/
theorem toReal_nonneg (x : Value) : 0 ≤ x.toReal := by
  cases x <;> norm_num

/-- **The two types.** -/
theorem univ_eq : (univ : Finset Value) = {low, high} := rfl

/-- **Sum over the two types.** -/
theorem sum_univ (g : Value → ℝ) : ∑ x, g x = g low + g high := by
  rw [univ_eq, sum_pair (by decide)]

end Value

open Value

/-- **The other buyer.** -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem other_zero : other 0 = 1 := rfl

@[simp] theorem other_one : other 1 = 0 := rfl

/-- **A two-buyer profile is the pair of its entries.** -/
theorem profile_eq (θ : Fin 2 → Value) : θ = ![θ 0, θ 1] := by
  funext j; fin_cases j <;> rfl

/-- **Prior on a type.** Each type has probability `1 / 2`. -/
noncomputable def typeProb (_ : Value) : ℝ := 1 / 2

/-- **Independent prior.** The probability of a type profile is the product of the buyers'
type probabilities: the two types are independent and identically distributed. -/
noncomputable def prior (θ : Fin 2 → Value) : ℝ := ∏ i, typeProb (θ i)

/-- **Every profile has probability `1 / 4`.** -/
theorem prior_eq (θ : Fin 2 → Value) : prior θ = 1 / 4 := by
  simp only [prior, typeProb, Fin.prod_univ_two]
  norm_num

/-- **Expectation over type profiles.** -/
noncomputable def expect (g : (Fin 2 → Value) → ℝ) : ℝ := ∑ θ, prior θ * g θ

/-- **Expectation as an average of the four profiles.** -/
theorem expect_eq (g : (Fin 2 → Value) → ℝ) :
    expect g = (g ![low, low] + g ![low, high] + g ![high, low] + g ![high, high]) / 4 := by
  have hs : ∀ q : Value × Value, (finTwoArrowEquiv Value).symm q = ![q.1, q.2] := fun _ => rfl
  unfold expect
  rw [← (finTwoArrowEquiv Value).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Value.sum_univ, prior_eq, hs]
  ring

/-- **The prior is normalized.** -/
theorem expect_one : expect (fun _ => 1) = 1 := by
  rw [expect_eq]; norm_num

/-! ### The ordinary second-price auction as a VCG mechanism -/

/-- **Single-item valuation of a type.** Buyer `i` of type `x` values the alternative "buyer `a`
wins" at `x` if `a = i` and at `0` otherwise. -/
def saleValue (i : Fin 2) (x : Value) (a : Fin 2) : ℝ := if a = i then x.toReal else 0

/-- **Welfare-maximizing winner, buyer `0` first in a tie.** Defined for every valuation profile
over the two alternatives "buyer `0` wins" and "buyer `1` wins". -/
noncomputable def vcgWinner (v : Fin 2 → Fin 2 → ℝ) : Fin 2 :=
  if VCG.welfare v 1 ≤ VCG.welfare v 0 then 0 else 1

/-- **`vcgWinner` maximizes welfare** at every valuation profile. -/
theorem vcgWinner_max (v : Fin 2 → Fin 2 → ℝ) (a : Fin 2) :
    VCG.welfare v a ≤ VCG.welfare v (vcgWinner v) := by
  unfold vcgWinner
  fin_cases a <;> split_ifs with h <;> simp at * <;> linarith

/-- **Ordinary second-price winner.** The higher bidder wins; buyer `0` wins a tie. -/
noncomputable def secondPriceWinner (θ : Fin 2 → Value) : Fin 2 :=
  if (θ 1).toReal ≤ (θ 0).toReal then 0 else 1

/-- **Ordinary second-price payment.** The winner pays the other bid; the loser pays nothing. -/
noncomputable def secondPricePayment (θ : Fin 2 → Value) (i : Fin 2) : ℝ :=
  if secondPriceWinner θ = i then (θ (other i)).toReal else 0

/-- **Welfare of a winner**: the winner's value. -/
theorem welfare_saleValue (θ : Fin 2 → Value) (a : Fin 2) :
    VCG.welfare (toValuation saleValue θ) a = (θ a).toReal := by
  simp only [VCG.welfare, toValuation, saleValue, Fin.sum_univ_two]
  fin_cases a <;> simp

/-- **Others' welfare of a winner**: `0` if `i` wins, the winner's value otherwise. -/
theorem othersWelfare_saleValue (θ : Fin 2 → Value) (i a : Fin 2) :
    VCG.othersWelfare (toValuation saleValue θ) i a = if a = i then 0 else (θ a).toReal := by
  have h := VCG.welfare_eq (toValuation saleValue θ) i a
  rw [welfare_saleValue] at h
  simp only [toValuation, saleValue] at h
  split_ifs at h ⊢ with ha
  · subst ha; linarith
  · linarith

/-- **Maximum over two alternatives.** -/
theorem sup'_fin_two (g : Fin 2 → ℝ) : univ.sup' univ_nonempty g = max (g 0) (g 1) := by
  apply le_antisymm
  · refine sup'_le _ _ fun b _ => ?_
    fin_cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' g (mem_univ 0)) (le_sup' g (mem_univ 1))

/-- **The ordinary second-price auction is VCG with Clarke pivot payments.** On the two-buyer
domain, the welfare-maximizing winner is the second-price winner and the Clarke pivot payment
is the second-price payment. -/
theorem secondPrice_eq_vcg (θ : Fin 2 → Value) :
    vcgWinner (toValuation saleValue θ) = secondPriceWinner θ ∧
      ∀ i, VCG.grovesPayment vcgWinner VCG.clarkePivot (toValuation saleValue θ) i =
        secondPricePayment θ i := by
  have hw : vcgWinner (toValuation saleValue θ) = secondPriceWinner θ := by
    simp only [vcgWinner, secondPriceWinner, welfare_saleValue]
  refine ⟨hw, fun i => ?_⟩
  rw [profile_eq θ] at hw ⊢
  simp only [VCG.grovesPayment, VCG.clarkePivot, sup'_fin_two, othersWelfare_saleValue, hw,
    secondPricePayment, secondPriceWinner]
  fin_cases i <;> cases θ 0 <;> cases θ 1 <;> norm_num

/-- **The ordinary second-price auction is DSIC on the type domain**, as an instance of the VCG
theorem. -/
theorem secondPrice_isDSICOn : IsDSICOn saleValue secondPriceWinner secondPricePayment := by
  have h := isDSICOn_groves vcgWinner_max VCG.clarkePivot_independent saleValue
  intro i θ r
  have := h i θ r
  simp only [(secondPrice_eq_vcg _).1, (secondPrice_eq_vcg _).2] at this
  exact this

/-- **The ordinary second-price auction is ex-post IR on the type domain**, from the Clarke
pivot lemma (Nisan 2007, Lemma 9.20). -/
theorem secondPrice_isExPostIROn : IsExPostIROn saleValue secondPriceWinner secondPricePayment := by
  intro θ i
  have h := VCG.clarke_utility_nonneg (f := vcgWinner) (v := toValuation saleValue θ)
    (vcgWinner_max _) (fun j a => by
      simp only [toValuation, saleValue]; split_ifs
      · exact toReal_nonneg _
      · exact le_rfl) i
  rw [(secondPrice_eq_vcg θ).1, (secondPrice_eq_vcg θ).2] at h
  exact h

/-! ### The second-price auction with a reserve price -/

/-- **Valuation of a type over sale outcomes.** `none` means the item is not sold. -/
def reserveValue (i : Fin 2) (x : Value) (o : Option (Fin 2)) : ℝ :=
  if o = some i then x.toReal else 0

/-- **Reserve winner.** The higher bidder, buyer `0` first in a tie, gets the item if that bid is
at least the reserve price `r`; otherwise the item is not sold. -/
noncomputable def reserveWinner (r : ℝ) (θ : Fin 2 → Value) : Option (Fin 2) :=
  if (θ 1).toReal ≤ (θ 0).toReal then (if r ≤ (θ 0).toReal then some 0 else none)
  else (if r ≤ (θ 1).toReal then some 1 else none)

/-- **Reserve payment.** The winner pays the larger of the reserve price and the other bid. -/
noncomputable def reservePayment (r : ℝ) (θ : Fin 2 → Value) (i : Fin 2) : ℝ :=
  if reserveWinner r θ = some i then max r (θ (other i)).toReal else 0

/-- **The reserve auction is DSIC on the type domain**, for every reserve price `r`. -/
theorem reserve_isDSICOn (r : ℝ) :
    IsDSICOn reserveValue (reserveWinner r) (reservePayment r) := by
  intro i θ x
  rw [profile_eq θ]
  by_cases h1 : r ≤ 1 <;> by_cases h3 : r ≤ 3 <;>
    fin_cases i <;> cases θ 0 <;> cases θ 1 <;> cases x <;>
    simp [reserveValue, reserveWinner, reservePayment, max_def, h1, h3] <;>
    linarith

/-- **The reserve auction is ex-post IR on the type domain**, for every reserve price `r`. -/
theorem reserve_isExPostIROn (r : ℝ) :
    IsExPostIROn reserveValue (reserveWinner r) (reservePayment r) := by
  intro θ i
  rw [profile_eq θ]
  by_cases h1 : r ≤ 1 <;> by_cases h3 : r ≤ 3 <;>
    fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
    simp [reserveValue, reserveWinner, reservePayment, max_def, h1, h3]

/-! ### Welfare and revenue -/

/-- **Realized welfare of the ordinary auction**: the winner's value. -/
noncomputable def secondPriceWelfare (θ : Fin 2 → Value) : ℝ := (θ (secondPriceWinner θ)).toReal

/-- **Realized revenue of the ordinary auction**: the sum of the payments. -/
noncomputable def secondPriceRevenue (θ : Fin 2 → Value) : ℝ := ∑ i, secondPricePayment θ i

/-- **Realized welfare of the reserve auction**: the winner's value, `0` if unsold. -/
noncomputable def reserveWelfare (r : ℝ) (θ : Fin 2 → Value) : ℝ :=
  match reserveWinner r θ with
  | some i => (θ i).toReal
  | none => 0

/-- **Realized revenue of the reserve auction**: the sum of the payments. -/
noncomputable def reserveRevenue (r : ℝ) (θ : Fin 2 → Value) : ℝ := ∑ i, reservePayment r θ i

/-- **Payoffs in the ordinary auction.** The winner keeps its value minus the other bid; the
loser gets `0`. -/
theorem payoff_secondPrice (θ : Fin 2 → Value) (i : Fin 2) :
    payoff saleValue secondPriceWinner secondPricePayment θ i =
      if secondPriceWinner θ = i then (θ i).toReal - (θ (other i)).toReal else 0 := by
  rw [profile_eq θ]
  fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
    norm_num [payoff, saleValue, secondPriceWinner, secondPricePayment]

/-- **The reserve price `3` leaves the buyers nothing.** Every buyer's payoff is `0` at every
profile. -/
theorem payoff_reserve_three (θ : Fin 2 → Value) (i : Fin 2) :
    payoff reserveValue (reserveWinner 3) (reservePayment 3) θ i = 0 := by
  rw [profile_eq θ]
  fin_cases i <;> cases θ 0 <;> cases θ 1 <;>
    norm_num [payoff, reserveValue, reserveWinner, reservePayment]

/-- **Expected buyer surplus of the ordinary auction is `1`**, the gap between its expected
welfare `5 / 2` and its expected revenue `3 / 2`. -/
theorem expectedSurplus_secondPrice :
    expect (fun θ => ∑ i, payoff saleValue secondPriceWinner secondPricePayment θ i) = 1 := by
  simp only [payoff_secondPrice, expect_eq, Fin.sum_univ_two]
  norm_num [secondPriceWinner]

/-- **Expected revenue of the ordinary auction is `3 / 2`.** -/
theorem expectedRevenue_secondPrice : expect secondPriceRevenue = 3 / 2 := by
  rw [expect_eq]
  simp [secondPriceRevenue, secondPricePayment, secondPriceWinner]
  norm_num

/-- **Expected revenue of the reserve price `3` is `9 / 4`.** -/
theorem expectedRevenue_reserve_three : expect (reserveRevenue 3) = 9 / 4 := by
  rw [expect_eq]
  simp [reserveRevenue, reservePayment, reserveWinner]
  norm_num

/-- **Expected welfare of the ordinary auction is `5 / 2`.** -/
theorem expectedWelfare_secondPrice : expect secondPriceWelfare = 5 / 2 := by
  rw [expect_eq]
  simp [secondPriceWelfare, secondPriceWinner]
  norm_num

/-- **Expected welfare of the reserve price `3` is `9 / 4`.** -/
theorem expectedWelfare_reserve_three : expect (reserveWelfare 3) = 9 / 4 := by
  rw [expect_eq]
  simp [reserveWelfare, reserveWinner]
  norm_num

/-- **The reserve price raises strictly more revenue**: `3 / 2 < 9 / 4`. This compares two
mechanisms; it does not claim that the reserve price `3` is revenue-optimal. -/
theorem revenue_secondPrice_lt_reserve :
    expect secondPriceRevenue < expect (reserveRevenue 3) := by
  rw [expectedRevenue_secondPrice, expectedRevenue_reserve_three]; norm_num

/-- **The ordinary auction is strictly more efficient**: `9 / 4 < 5 / 2`. -/
theorem welfare_reserve_lt_secondPrice :
    expect (reserveWelfare 3) < expect secondPriceWelfare := by
  rw [expectedWelfare_secondPrice, expectedWelfare_reserve_three]; norm_num

end Domains.Economics.MechanismDesign.TwoBidderReserve
