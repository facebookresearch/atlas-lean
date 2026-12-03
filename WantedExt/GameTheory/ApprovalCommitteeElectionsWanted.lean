/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
public import MathlibExt.Order.StrictTotalOrder

/-!
# Approval-based committee elections

An approval election (§2 of the source) has a finite voter set with `n ≥ 1`, a finite candidate
set `C`, an approval ballot `A i ⊆ C` (possibly empty) for each voter `i`, and a committee size
`k` with `1 ≤ k ≤ |C|`; a committee is a `k`-subset `W` of `C`. The §2.1 rules select winning
committees: AV maximizes `∑ i, |A i ∩ W|`; SAV maximizes the satisfaction-weighted approvals
(empty ballots contribute nothing); PAV maximizes the harmonic-weight sum; MAV minimizes the
largest ballot distance; GreedyAV starts from `∅` and repeatedly seats a candidate approved by
the most voters approving no seated candidate, completing the remaining seats arbitrarily. Each
rule is resolute only after a stated tie-breaking order.

The rules are the proved definitions of
`MathlibExt.GameTheory.SocialChoice.ApprovalCommittee`, reused here through
`IsApprovalCommitteeWinner`; this module adds the §2 election data and the resolute, tie-broken
selection of a single winning committee (`resoluteApprovalCommittee`).
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
open MathlibExt.Order (StrictTotalOrder)

/-- The five approval-based committee rules of §2.1: approval voting (AV), satisfaction approval
voting (SAV), proportional approval voting (PAV), minimax approval voting (MAV), and GreedyAV. -/
public inductive ApprovalCommitteeRule : Type
  | AV | SAV | PAV | MAV | GreedyAV

/-- `W` wins under `rule` for `(A, k)` before tie-breaking (§2.1). AV, SAV, PAV and MAV winners
maximize (respectively, for MAV, minimize) their score over the `k`-subsets of the candidates;
GreedyAV winners are the committees a GreedyAV run reaches after `k` rounds. -/
public def IsApprovalCommitteeWinner {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (W : Finset C) : ApprovalCommitteeRule → Prop
  | .AV => IsAVCommittee A k W
  | .SAV => IsSAVCommittee A k W
  | .PAV => IsPAVCommittee A k W
  | .MAV => IsMAVCommittee A k W
  | .GreedyAV => IsGreedyAVRun A k W

/-- **Approval-based committee elections** (H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman
and T. Walsh, *Justified Representation in Approval-Based Committee Voting*, Soc. Choice Welf. 48
(2017), §2 (the model) and §2.1 (the rules AV, SAV, PAV, GreedyAV and MAV, and the deterministic
tie-breaking convention); arXiv:1407.8269). An approval election has a finite voter set with
`n ≥ 1` (`hn`), a finite candidate set `C`, approval ballots `A i ⊆ C` (possibly empty), and a
committee size with `1 ≤ k ≤ |C|` (`hk`); a committee is a `k`-subset `W` of `C`. AV winners
maximize `∑ i, |A i ∩ W|` (`avScore_eq_sum_card_inter`); SAV winners maximize
`∑ i, |W ∩ A i| / |A i|`, with empty ballots contributing `0` (`savScore`); PAV winners maximize
`∑ i, harmonic |W ∩ A i|` (`pavScore`); MAV winners minimize the largest Hamming distance to a
ballot (`mavScore`); GreedyAV winners are the `k`-round runs from `∅`, each round seating a
candidate of maximal `uncoveredSupport` (`IsGreedyAVRun`), with arbitrary completion once every
remaining candidate has count `0`. Each rule is resolute only after a stated tie-breaking order:
given such an order (`tiebreak`), the rule selects the least of its winning committees. -/
public def_wanted resoluteApprovalCommittee (V C : Type*) [Fintype V] [Fintype C]
    [DecidableEq C] (A : V → Finset C) (k : ℕ) (hn : 1 ≤ Fintype.card V)
    (hk : 1 ≤ k ∧ k ≤ Fintype.card C) (rule : ApprovalCommitteeRule)
    (tiebreak : StrictTotalOrder (Finset C)) :
    {W : Finset C // IsApprovalCommitteeWinner A k W rule ∧
      ∀ W' : Finset C, IsApprovalCommitteeWinner A k W' rule → W = W' ∨ tiebreak.lt W W'}

end

end MetaMathlibExt
