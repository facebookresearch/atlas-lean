/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import MathlibExt.GameTheory.MechanismDesign.SingleMinded
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Truthful mechanisms for single-minded bidders

A single-minded bidder wants one nonempty set `T` of goods and values it at `v ≥ 0`: it values a
set `A` of goods at `v` if `T ⊆ A` and at `0` otherwise. Each bidder reports a nonempty request
`S` and a bid `b ≥ 0`; a mechanism chooses the winners, gives each winner exactly the goods it
requests and each loser nothing, and charges payments. When losers pay nothing, payments are
nonnegative and truthful bidders have nonnegative utility, the mechanism is dominant-strategy
incentive compatible exactly when, for every bidder and every report of the others, winning is
preserved by a smaller request at a strictly higher bid and every winner pays its critical value,
the infimum of the bids with which it wins with its request.

## Main results

* `isDominantStrategyIncentiveCompatible_iff_forall_monotone_and_critical`: the
  characterization.

## Implementation notes

A report, or a type, is an element of `{S : Finset G // S.Nonempty} × ℝ≥0`, and a mechanism is
a pair of maps `win` (the finite set of winners) and `pay` (the payments) on the profiles of
reports. `outcome win pay r` gives each winner its requested goods and each loser nothing, with
the payments `pay r`; `reportUtility i t` is the utility of bidder `i` of type `t`, through
`SingleMinded.value`; and dominant-strategy incentive compatibility is
`IsDominantStrategyIncentiveCompatible` for these utilities. With the reports of the bidders
other than `i` taken from a profile `r`, `winsAt win r i S b` says that `i` wins with the request
`S` and the bid `b`, so that `SingleMinded.winSet (winsAt win r i) S` is the set `D(S)` of the
winning bids for `S` and `SingleMinded.criticalPrice (winsAt win r i) S` its infimum, the
critical value.

The sufficient direction does not use individual rationality or nonnegative payments
(`isDominantStrategyIncentiveCompatible_of_monotone_of_critical`). For the necessary direction,
two winning bids for one request pay the same amount, as each type could bid the other; by
individual rationality that amount is at most every winning bid, so at most their infimum. Every
nonnegative bid below that infimum loses, and a losing type could win at that amount, so the
amount is at least every such bid; as payments are nonnegative, it is at least the infimum.
Winning with a request at some bid but losing with a smaller request at a strictly higher bid
would let the second type gain by imitating the first.

The disjointness of the winners' requests, part of an exact allocation, is not used.

Public helpers: `outcome`, `reportUtility`, `winsAt`, `reportUtility_outcome_update`,
`winsAt_iff`, `mem_winSet_iff_mem_win`, `utility_le_utility_truthful_of_monotone_of_critical`,
`isDominantStrategyIncentiveCompatible_of_monotone_of_critical`,
`monotone_of_isDominantStrategyIncentiveCompatible` and
`critical_of_isDominantStrategyIncentiveCompatible`.

## References

* L. Blumrosen and N. Nisan, *Combinatorial auctions*, Chapter 11 of N. Nisan, T. Roughgarden,
  É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press,
  2007; numbering of the authors' draft on the second author's page (the version read), in which
  the chapter is Chapter 1.
* D. Lehmann, L. I. O'Callaghan and Y. Shoham, *Truth revelation in approximately efficient
  combinatorial auctions*, Journal of the ACM 49(5) (2002), 577–602; numbering of
  arXiv:cs/0202017v1 (the version read).
-/

@[expose] public section

open Function NNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleMinded

variable {I G : Type*} [DecidableEq I]

set_option hygiene false in
/-- Reports and types: a nonempty request and a nonnegative bid. -/
local notation "Rep" => {S : Finset G // S.Nonempty} × ℝ≥0

-- The outcome of the mechanism with winners `win` and payments `pay` at the reports `r`: each
-- winner receives the goods it requests, each loser nothing, and each bidder pays its payment.
noncomputable def outcome (win : (I → Rep) → Finset I) (pay : (I → Rep) → I → ℝ)
    (r : I → Rep) : (I → Finset G) × (I → ℝ) :=
  (fun j => if j ∈ win r then ((r j).1 : Finset G) else ∅, pay r)

-- The utility of bidder `i` of type `t`, with true request `t.1` and value `t.2`, from the
-- outcome `o`: the value of its award minus its payment.
noncomputable def reportUtility (i : I) (t : Rep) (o : (I → Finset G) × (I → ℝ)) : ℝ :=
  value (t.1 : Finset G) (t.2 : ℝ) (o.1 i) - o.2 i

-- With the reports of the bidders other than `i` taken from `r`, bidder `i` wins with the
-- nonempty request `S` and the bid `b ≥ 0`.
def winsAt (win : (I → Rep) → Finset I) (r : I → Rep) (i : I) (S : Finset G) (b : ℝ) : Prop :=
  ∃ (hS : S.Nonempty) (hb : 0 ≤ b), i ∈ win (update r i (⟨S, hS⟩, ⟨b, hb⟩))

variable (win : (I → Rep) → Finset I) (pay : (I → Rep) → I → ℝ)

-- The utility of bidder `i` of type `t` when it reports `x` and the others report as in `r`.
theorem reportUtility_outcome_update (r : I → Rep) (i : I) (t x : Rep) :
    reportUtility i t (outcome win pay (update r i x)) =
      (if i ∈ win (update r i x) then value (t.1 : Finset G) (t.2 : ℝ) (x.1 : Finset G) else 0) -
        pay (update r i x) i := by
  unfold reportUtility outcome
  simp only [update_self]
  split_ifs with h
  · rfl
  · rw [value_of_not_subset]
    intro hsub
    exact (Finset.subset_empty.1 hsub ▸ t.1.2).ne_empty rfl

-- A report wins exactly when `winsAt` holds for its request and bid.
theorem winsAt_iff (r : I → Rep) (i : I) (x : Rep) :
    winsAt win r i (x.1 : Finset G) (x.2 : ℝ) ↔ i ∈ win (update r i x) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.1.2, x.2.2, h⟩⟩

-- The bid of a report is a winning bid for its request exactly when the report wins.
theorem mem_winSet_iff_mem_win (r : I → Rep) (i : I) (x : Rep) :
    (x.2 : ℝ) ∈ winSet (winsAt win r i) (x.1 : Finset G) ↔ i ∈ win (update r i x) :=
  ⟨fun h => (winsAt_iff win r i x).1 h.2, fun h => ⟨x.2.2, (winsAt_iff win r i x).2 h⟩⟩

-- With losers paying nothing, strict-value monotonicity and critical payments, no report of
-- bidder `i` gives it more utility than reporting its type, whatever the others report.
theorem utility_le_utility_truthful_of_monotone_of_critical
    (hloss : ∀ r i, i ∉ win r → pay r i = 0)
    (hmono : ∀ (i : I) (r : I → Rep) (x y : Rep), i ∈ win (update r i x) →
      (y.1 : Finset G) ⊆ x.1 → (x.2 : ℝ) < y.2 → i ∈ win (update r i y))
    (hcrit : ∀ (i : I) (r : I → Rep) (x : Rep), i ∈ win (update r i x) →
      pay (update r i x) i = criticalPrice (winsAt win r i) (x.1 : Finset G))
    (r : I → Rep) (i : I) (t x : Rep) :
    reportUtility i t (outcome win pay (update r i x)) ≤
      reportUtility i t (outcome win pay (update r i t)) := by
  set W := winSet (winsAt win r i) with hW
  set c := criticalPrice (winsAt win r i) with hc
  -- The truthful utility is nonnegative.
  have htruth : 0 ≤ reportUtility i t (outcome win pay (update r i t)) := by
    rw [reportUtility_outcome_update]
    by_cases htw : i ∈ win (update r i t)
    · rw [ite_eq_left htw, hcrit i r t htw, value_of_subset (Finset.Subset.refl _)]
      have := criticalPrice_le_of_mem ((mem_winSet_iff_mem_win win r i t).2 htw)
      linarith
    · rw [ite_eq_right htw, hloss _ _ htw]
      norm_num
  by_cases hxw : i ∈ win (update r i x)
  · have hxW : (x.2 : ℝ) ∈ W x.1 := (mem_winSet_iff_mem_win win r i x).2 hxw
    by_cases hsub : (t.1 : Finset G) ⊆ x.1
    · -- Every bid strictly above a winning bid for `x.1` wins for the smaller request `t.1`.
      have hup : ∀ b ∈ W x.1, ∀ ε : ℝ, 0 < ε → b + ε ∈ W t.1 := by
        rintro b ⟨hb, hbS, hb', hbw⟩ ε hε
        have hy := hmono i r (x.1, ⟨b, hb⟩) (t.1, ⟨b + ε, by linarith⟩) hbw hsub
          (lt_add_of_pos_right b hε)
        exact (mem_winSet_iff_mem_win win r i (t.1, ⟨b + ε, by linarith⟩)).2 hy
      have hWt : (W t.1).Nonempty := ⟨_, hup _ hxW 1 one_pos⟩
      -- So the critical value of `t.1` is at most that of `x.1`.
      have hcle : c t.1 ≤ c x.1 := by
        refine le_csInf ⟨_, hxW⟩ fun b hb => le_of_forall_sub_le fun ε hε => ?_
        have := criticalPrice_le_of_mem (hup b hb ε hε)
        linarith
      rw [reportUtility_outcome_update, ite_eq_left hxw, hcrit i r x hxw, value_of_subset hsub]
      by_cases htw : i ∈ win (update r i t)
      · rw [reportUtility_outcome_update, ite_eq_left htw, hcrit i r t htw,
          value_of_subset (Finset.Subset.refl _)]
        linarith
      · -- A losing value is at most every winning bid, so at most the critical value.
        have hvle : (t.2 : ℝ) ≤ c t.1 := by
          refine le_csInf hWt fun b hb => ?_
          by_contra hlt
          obtain ⟨hb0, hbS, hb', hbw⟩ := hb
          exact htw (hmono i r (t.1, ⟨b, hb0⟩) t hbw (Finset.Subset.refl _) (not_le.1 hlt))
        rw [reportUtility_outcome_update, ite_eq_right htw, hloss _ _ htw]
        linarith
    · have hcx : 0 ≤ c x.1 := criticalPrice_nonneg ⟨_, hxW⟩
      rw [reportUtility_outcome_update, ite_eq_left hxw, hcrit i r x hxw, value_of_not_subset hsub]
      linarith
  · rw [reportUtility_outcome_update, ite_eq_right hxw, hloss _ _ hxw]
    linarith

-- The sufficient direction, which needs neither individual rationality nor nonnegative
-- payments.
theorem isDominantStrategyIncentiveCompatible_of_monotone_of_critical
    (hloss : ∀ r i, i ∉ win r → pay r i = 0)
    (hmono : ∀ (i : I) (r : I → Rep) (x y : Rep), i ∈ win (update r i x) →
      (y.1 : Finset G) ⊆ x.1 → (x.2 : ℝ) < y.2 → i ∈ win (update r i y))
    (hcrit : ∀ (i : I) (r : I → Rep) (x : Rep), i ∈ win (update r i x) →
      pay (update r i x) i = criticalPrice (winsAt win r i) (x.1 : Finset G)) :
    IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := G) i)
      (outcome win pay) := by
  intro i θ x
  have h := utility_le_utility_truthful_of_monotone_of_critical win pay hloss hmono hcrit θ i
    (θ i) x
  rwa [update_eq_self] at h

-- Under dominant-strategy incentive compatibility, bidder `i` gains nothing by reporting `x`
-- instead of its type `t`, whatever the others report.
private theorem utility_le_of_isDSIC
    (hD : IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := G) i)
      (outcome win pay)) (r : I → Rep) (i : I) (t x : Rep) :
    reportUtility i t (outcome win pay (update r i x)) ≤
      reportUtility i t (outcome win pay (update r i t)) := by
  have h := hD i (update r i t) x
  rwa [update_idem, update_self] at h

-- Under individual rationality, a winning report pays at most its bid.
private theorem pay_le_bid (hIR : ∀ r i, 0 ≤ reportUtility i (r i) (outcome win pay r))
    (r : I → Rep) (i : I) (x : Rep) (hx : i ∈ win (update r i x)) :
    pay (update r i x) i ≤ x.2 := by
  have h := hIR (update r i x) i
  rw [update_self, reportUtility_outcome_update, ite_eq_left hx,
    value_of_subset (Finset.Subset.refl _)] at h
  linarith

-- Dominant-strategy incentive compatibility, with losers paying nothing and individual
-- rationality, implies strict-value monotonicity.
theorem monotone_of_isDominantStrategyIncentiveCompatible
    (hloss : ∀ r i, i ∉ win r → pay r i = 0)
    (hIR : ∀ r i, 0 ≤ reportUtility i (r i) (outcome win pay r))
    (hD : IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := G) i)
      (outcome win pay))
    (i : I) (r : I → Rep) (x y : Rep) (hx : i ∈ win (update r i x))
    (hsub : (y.1 : Finset G) ⊆ x.1) (hlt : (x.2 : ℝ) < y.2) : i ∈ win (update r i y) := by
  by_contra hy
  have h := utility_le_of_isDSIC win pay hD r i y x
  have hp := pay_le_bid win pay hIR r i x hx
  rw [reportUtility_outcome_update, reportUtility_outcome_update, ite_eq_left hx, ite_eq_right hy,
    hloss _ _ hy, value_of_subset hsub] at h
  linarith

-- Dominant-strategy incentive compatibility, with losers paying nothing, nonnegative payments
-- and individual rationality, implies critical payments.
theorem critical_of_isDominantStrategyIncentiveCompatible
    (hloss : ∀ r i, i ∉ win r → pay r i = 0) (hnonneg : ∀ r i, 0 ≤ pay r i)
    (hIR : ∀ r i, 0 ≤ reportUtility i (r i) (outcome win pay r))
    (hD : IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := G) i)
      (outcome win pay))
    (i : I) (r : I → Rep) (x : Rep) (hx : i ∈ win (update r i x)) :
    pay (update r i x) i = criticalPrice (winsAt win r i) (x.1 : Finset G) := by
  set S : Finset G := (x.1 : Finset G) with hS
  -- Two winning reports with the same request pay the same amount.
  have hsame : ∀ y : Rep, y.1 = x.1 → i ∈ win (update r i y) →
      pay (update r i y) i = pay (update r i x) i := by
    intro y hyx hy
    have h1 := utility_le_of_isDSIC win pay hD r i x y
    have h2 := utility_le_of_isDSIC win pay hD r i y x
    rw [reportUtility_outcome_update, reportUtility_outcome_update, ite_eq_left hx, ite_eq_left hy,
      hyx, value_of_subset (Finset.Subset.refl _)] at h1
    rw [reportUtility_outcome_update, reportUtility_outcome_update, ite_eq_left hx, ite_eq_left hy,
      ← hyx, value_of_subset (Finset.Subset.refl _)] at h2
    linarith
  have hxW : (x.2 : ℝ) ∈ winSet (winsAt win r i) S := (mem_winSet_iff_mem_win win r i x).2 hx
  apply le_antisymm
  · -- The payment is at most every winning bid for `S`.
    refine le_csInf ⟨_, hxW⟩ fun b hb => ?_
    obtain ⟨hb0, hbS, hb', hbw⟩ := hb
    have hy : i ∈ win (update r i (x.1, ⟨b, hb0⟩)) := hbw
    have := pay_le_bid win pay hIR r i (x.1, ⟨b, hb0⟩) hy
    rw [hsame (x.1, ⟨b, hb0⟩) rfl hy] at this
    exact this
  · -- A bid between the payment and the critical value would lose but gain by imitating `x`.
    by_contra hlt'
    have hlt := not_le.1 hlt'
    set p := pay (update r i x) i with hp
    have hp0 : 0 ≤ p := hnonneg _ _
    set z : ℝ := (p + criticalPrice (winsAt win r i) S) / 2 with hz
    have hz0 : 0 ≤ z := by
      have := criticalPrice_nonneg (wins := winsAt win r i) ⟨_, hxW⟩
      rw [hz]
      linarith
    have hzc : z < criticalPrice (winsAt win r i) S := by
      rw [hz]
      linarith
    have hzl : i ∉ win (update r i (x.1, ⟨z, hz0⟩)) := fun hzw =>
      notMem_winSet_of_lt_criticalPrice hzc
        ((mem_winSet_iff_mem_win win r i (x.1, ⟨z, hz0⟩)).2 hzw)
    have h := utility_le_of_isDSIC win pay hD r i (x.1, ⟨z, hz0⟩) x
    rw [reportUtility_outcome_update, reportUtility_outcome_update, ite_eq_left hx,
      ite_eq_right hzl, hloss _ _ hzl, value_of_subset (Finset.Subset.refl _)] at h
    change z - p ≤ 0 - 0 at h
    have hpz : p < z := by
      rw [hz]
      linarith
    linarith

/-- **Truthful mechanisms for single-minded bidders.** Let `I` be a type of bidders and `G` a
type of goods. A report, or a type, of a bidder is a pair `(S, b)` of a nonempty finite set `S`
of goods and a real number `b ≥ 0`, its request and its bid. A mechanism assigns to each profile
`r` of reports, one for each bidder, a finite set of winners and a payment `p_i(r)` of each
bidder `i`; a winner receives exactly the goods it requests, and a loser nothing. A bidder of type
`(T, v)` that receives a set `A` of goods and pays `p` has utility `v - p` if `T ⊆ A` and `-p`
otherwise. Suppose that losers pay `0`, that all payments are nonnegative, and that each bidder
has nonnegative utility when every bidder reports its type (ex-post individual rationality).
Then the mechanism is dominant-strategy incentive compatible, that is, no bidder can increase its
utility, whatever the others report, by reporting anything other than its type, if and only if,
for every bidder `i` and all reports of the other bidders:

1. (*strict-value monotonicity*) if `i` wins with the report `(S, b)`, then it wins with
   `(S', b')` for every nonempty `S' ⊆ S` and every `b' > b`;
2. (*critical payments*) if `i` wins with the report `(S, b)`, it pays `inf D(S)`, where `D(S)`
   is the set of the bids `b' ≥ 0` with which `i` wins with the request `S`.

Source's version: Blumrosen and Nisan state the equivalence for mechanisms in which losers pay
`0`, with a monotonicity under which a winning bidder keeps winning for any higher bid and any
subset of its request, and prove that the two conditions suffice; Lehmann, O'Callaghan and Shoham
prove that exactness, monotonicity in the form that a smaller or equal request at a higher or
equal bid keeps winning, zero payments for losers and critical payments suffice, and remark that
critical payments are necessary in the presence of the others. Here monotonicity is strict-value
monotonicity, which requires a strictly higher bid, and the necessary direction uses nonnegative
payments and individual rationality; the winners' requests need not be disjoint.

Source: L. Blumrosen and N. Nisan, "Combinatorial auctions", Chapter 11 of N. Nisan,
T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
University Press, 2007; numbering of the authors' draft on the second author's page (the version
read), in which the chapter is Chapter 1: Definition 1.7 and Lemma 1.9, with the proof of its
sufficient direction. D. Lehmann, L. I. O'Callaghan and Y. Shoham, "Truth revelation in
approximately efficient combinatorial auctions", *Journal of the ACM* 49(5) (2002), 577–602;
numbering of arXiv:cs/0202017v1 (the version read): Section 9, Lemmas 1–5 and Theorem 4, and the
remark there that critical payments are necessary. -/
theorem isDominantStrategyIncentiveCompatible_iff_forall_monotone_and_critical
    (hloss : ∀ r i, i ∉ win r → pay r i = 0) (hnonneg : ∀ r i, 0 ≤ pay r i)
    (hIR : ∀ r i, 0 ≤ reportUtility i (r i) (outcome win pay r)) :
    IsDominantStrategyIncentiveCompatible (fun i => reportUtility (G := G) i)
        (outcome win pay) ↔
      ∀ (i : I) (r : I → Rep),
        (∀ x y : Rep, i ∈ win (update r i x) → (y.1 : Finset G) ⊆ x.1 → (x.2 : ℝ) < y.2 →
            i ∈ win (update r i y)) ∧
        ∀ x : Rep, i ∈ win (update r i x) →
          pay (update r i x) i = criticalPrice (winsAt win r i) (x.1 : Finset G) := by
  constructor
  · intro hD i r
    exact ⟨fun x y hx hsub hlt =>
        monotone_of_isDominantStrategyIncentiveCompatible win pay hloss hIR hD i r x y hx hsub hlt,
      fun x hx => critical_of_isDominantStrategyIncentiveCompatible win pay hloss hnonneg hIR hD
        i r x hx⟩
  · intro h
    exact isDominantStrategyIncentiveCompatible_of_monotone_of_critical win pay hloss
      (fun i r x y => (h i r).1 x y) (fun i r x => (h i r).2 x)

end MathlibExt.GameTheory.MechanismDesign.SingleMinded
