/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.SingleMinded

/-- A request is a nonempty finite set of goods. -/
abbrev Request (G : Type*) := {S : Finset G // S.Nonempty}

/-- A bidder's true type or report is a pair consisting of a nonempty finite set of goods and a
nonnegative real value. -/
abbrev BidderType (G : Type*) := Request G × NNReal

/-- For finite types of goods and bidders, this record specifies a single-minded auction's
operations and their laws. A bidder values an award at its true value if the award contains its true
request, and at zero otherwise. A winner receives its reported request; a loser receives nothing.
Exactness means that at every report profile distinct winners' requests are disjoint and losers pay
zero. Utility is the true value of the award minus the payment, so a winner whose report omits a
desired good has utility equal to minus its payment. At fixed other reports, the winning bids for a
request are the nonnegative bids with which the bidder wins. Strict-value monotonicity means a win
is preserved by a smaller or equal request at a strictly higher bid. The critical value is the
infimum of those bids when the winning set is nonempty, and is absent otherwise. -/
structure AuctionDefinitions (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] where
  value : BidderType G → Finset G → ℝ
  award : (I → BidderType G) → Finset I → I → Finset G
  isExact : ((I → BidderType G) → Finset I) → ((I → BidderType G) → I → ℝ) → Prop
  utility : BidderType G → (I → BidderType G) → Finset I → (I → ℝ) → I → ℝ
  winningBids : ((I → BidderType G) → Finset I) → (i : I) →
    Taxation.OtherReports (fun _ : I ↦ BidderType G) i → Request G → Set ℝ
  strictValueMonotone : ((I → BidderType G) → Finset I) → Prop
  criticalValue : ((I → BidderType G) → Finset I) → (i : I) →
    Taxation.OtherReports (fun _ : I ↦ BidderType G) i → Request G → Option ℝ
  value_spec : ∀ t A, value t A = if t.1.val ⊆ A then (t.2 : ℝ) else 0
  award_spec : ∀ reports W i, award reports W i = if i ∈ W then (reports i).1.val else ∅
  isExact_spec : ∀ winners payment, isExact winners payment ↔
    ∀ reports,
      (∀ i ∈ winners reports, ∀ j ∈ winners reports, i ≠ j →
        Disjoint (reports i).1.val (reports j).1.val) ∧
      (∀ i, i ∉ winners reports → payment reports i = 0)
  utility_spec : ∀ t reports W p i,
    utility t reports W p i =
      Taxation.quasilinearUtility
        (fun (j : I) (v : BidderType G) (A : I → Finset G) ↦ value v (A j))
        i t (award reports W, p)
  utility_missing_good : ∀ t reports W p i, i ∈ W →
    ¬t.1.val ⊆ (reports i).1.val → utility t reports W p i = -p i
  winningBids_spec : ∀ winners i others S b,
    b ∈ winningBids winners i others S ↔
      ∃ hb : 0 ≤ b, i ∈ winners (Taxation.reportProfile others (S, ⟨b, hb⟩))
  strictValueMonotone_spec : ∀ winners, strictValueMonotone winners ↔
    ∀ i others S S' b b', b ∈ winningBids winners i others S →
      S'.val ⊆ S.val → b < b' → b' ∈ winningBids winners i others S'
  criticalValue_nonempty : ∀ winners i others S,
    (winningBids winners i others S).Nonempty →
      criticalValue winners i others S = some (sInf (winningBids winners i others S))
  criticalValue_empty : ∀ winners i others S, winningBids winners i others S = ∅ →
    criticalValue winners i others S = none

/-- **Single-minded bidders and combinatorial auction mechanisms.** For finite goods and
bidders, supply the valuation, exact awards, exactness predicate, quasilinear utility,
winning-bid sets, strict-value monotonicity predicate and optional critical values with the
laws in `AuctionDefinitions`. True types and reports are independent elements of the same
domain of nonempty requests and nonnegative real values. Exactness requires disjoint winning
requests and zero loser payments. Values use containment of the true request in the award;
a winner whose report omits a desired good has utility equal to the negative payment.

With other reports fixed, monotonicity allows a nonempty smaller or equal request and requires
a strictly larger bid. It imposes no condition at equal bids. A nonempty winning-bid set has
critical value its infimum, without requiring that infimum to win; an empty set has no price.

Sources: L. Blumrosen and N. Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory*,
Cambridge University Press, 2007, §11.2, Definitions 11.3, 11.4 and 11.7; Lemma 11.9.
D. Lehmann, L. I. O'Callaghan and Y. Shoham, “Truth revelation in approximately efficient
combinatorial auctions”, *Journal of the ACM* 49(5), 2002, §§5 and 9. -/
def_wanted singleMindedAuctionDefinitions (G I : Type*) [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I] : AuctionDefinitions G I

end MathlibExt.GameTheory.MechanismDesign.SingleMinded
