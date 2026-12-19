/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Ties
public import MathlibExt.Data.List.PairPenaltyMargin

/-!
# Majority margins, possible winners and decision inputs

Separating the constant price of unavoidable pairwise dissent from the penalty for
backward strict majorities gives an independently checkable lower bound. A majority
cycle can make the bound strict; the subset optimizer does not assume transitivity.
Different optimal rankings may put different candidates first. Taking the first entry
of only one returned order would therefore not give the entire winner set.
-/

public section
namespace Cslib.Algorithms.Lean.Kemeny
open List.PairPenalty Online.ListUpdate
open MetaMathlibExt.Complexity.NPComplete

/-- **Check an original-candidate consensus witness and its exact score without running
the optimizer.** This checks the proposed permutation and sums the raw inversion counts. It
checks neither ballot validity nor minimality: on a malformed profile its score is not a
certificate for the checked solver.

Source: `KemenyScoreFeasible`'s order and objective, evaluated directly. -/
@[expose] def check (m : ℕ) (votes : List (List ℕ)) (s : ℕ) (l : List ℕ) :=
  decide (l.Perm (List.range m) ∧ (votes.map (fun v => inv v l)).sum = s)

/-- **Every solved instance yields a certificate accepted by the direct verifier.**

Source: attainment in `solve_spec`. -/
theorem check_solve {m votes s l} (h : solve m votes = some (s, l)) : check m votes s l := by
  have ⟨perm,eq,_⟩ := (solve_spec ..).2 _ _ h; exact decide_eq_true ⟨perm,eq⟩

/-- **The minimum Kemeny score equals the unavoidable base plus the total weight of
backward majority margins in the returned ranking.** In particular, the returned score
hits the base exactly when the returned order respects every strict pairwise majority.

Source: ordered-pair baseline and margin decomposition applied to the voter tally. -/
theorem score_margin {m votes s l} (h : solve m votes = some (s, l)) :
    let p := penalty votes
    s = floorCost p (List.range m) + regret p l ∧
      (s = floorCost p (List.range m) ↔ l.Pairwise (fun x y => p x y ≤ p y x)) := by
  obtain ⟨accept,spec⟩ := solve_spec m votes; have ⟨perm,sc,_⟩ := spec _ _ h
  have wf := accept.mp (Option.isSome_iff_exists.mpr ⟨_,h⟩)
  have eq := penalty_eq_score votes l (perm.nodup_iff.mpr List.nodup_range)
    (fun v mv => perm.trans (wf v mv).symm)
  rw [← eq] at sc; dsimp only; rw [← sc,← floor_perm (penalty votes) perm]
  exact ⟨split_cost ..,floor_eq_iff ..⟩

/-- **Collect every candidate that can head a minimum-score ranking.** `winners m votes`
is `none` unless every ballot is a permutation of `List.range m`, as for `rankings`.
Otherwise it is `some W`, where `W` is the finite set of first entries of
the lists that `rankings m votes` returns (an empty list contributes nothing).

Source: projection of the exact tied family proved here. -/
@[expose] def winners (m : ℕ) (votes : List (List ℕ)) :=
  (rankings m votes).map (fun out => (out.filterMap List.head?).toFinset)

/-- **A possible winner heads some genuine global minimizer**, and every such first
candidate is present. If every ballot is a permutation of `List.range m`
(`WellFormed (m, votes, 0)`), then `winners m votes = some W`, and `x ∈ W` exactly when some
list `x :: l` is a permutation of `List.range m` whose sum over the ballots `v` of
`inv v (x :: l)` is at most the sum of `inv v q` for every permutation `q` of `List.range m`.

Source: `rankings_spec`, projected onto the first candidate of nonempty orders. -/
theorem winners_spec {m votes} (wf : KemenyScore.WellFormed (m, votes, 0)) :
    ∃ W, winners m votes = some W ∧ ∀ x, x ∈ W ↔ ∃ l : List ℕ,
      (x::l).Perm (List.range m) ∧ ∀ q, q.Perm (List.range m) →
        (votes.map (fun v => inv v (x::l))).sum ≤ (votes.map (fun v => inv v q)).sum := by
  obtain ⟨out,ret,_,spec⟩ := rankings_spec wf
  refine ⟨(out.filterMap List.head?).toFinset,by simp only [winners,ret,Option.map_some],?_⟩
  intro x
  simp only [List.mem_toFinset,List.mem_filterMap]; constructor
  · rintro ⟨l,ml,hx⟩; cases l with
    | nil => contradiction
    | cons y ys => obtain rfl := Option.some.inj hx; exact ⟨ys,(spec ..).mp ml⟩
  · rintro ⟨l,h⟩; exact ⟨x::l,(spec ..).mpr h,rfl⟩

/-- **On successfully decoded input, threshold the certified minimum for the actual
bitstring Kemeny decision.** No NP-hardness conclusion is inferred from the algorithm.

Source: repository's `KemenyScore.kemenyScoreDec` and `budget_iff`. -/
theorem decision_iff {bits m votes b} (decoded : MetaMathlibExt.BitstringEncoding.bitDecode
    (α := KemenyScore.KemenyScoreInstance) bits = some (m, votes, b)) :
    KemenyScore.kemenyScoreDec bits ↔ ∃ s l, solve m votes = some (s,l) ∧ s ≤ b := by
  rw [budget_iff]; simp [KemenyScore.kemenyScoreDec,decoded]

/-- **The same threshold specializes to the existing four-voter problem** by checking
the actual voter count. Four ballots are not treated as four distinct rankings.

Source: `KemenyScoreFourVoters.kemenyScoreFourVotersDec` on decoded instances. -/
theorem four_voters_iff {bits m votes b} (decoded : MetaMathlibExt.BitstringEncoding.bitDecode
    (α := KemenyScore.KemenyScoreInstance) bits = some (m, votes, b)) :
    KemenyScoreFourVoters.kemenyScoreFourVotersDec bits ↔ votes.length = 4 ∧
      ∃ s l, solve m votes = some (s,l) ∧ s ≤ b := by
  classical
  rw [budget_iff]; simp only [KemenyScoreFourVoters.kemenyScoreFourVotersDec,decoded]
  constructor
  · intro h; obtain ⟨⟨wf,four⟩,ok⟩ := of_decide_eq_true h; exact ⟨four,wf,ok⟩
  · rintro ⟨four,wf,ok⟩; exact decide_eq_true ⟨⟨wf,four⟩,ok⟩

end Cslib.Algorithms.Lean.Kemeny
