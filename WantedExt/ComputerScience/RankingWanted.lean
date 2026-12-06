/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.Ranking

public section

namespace Cslib.Algorithms.Lean.Online.Ranking

open scoped ENNReal

/-- **RANKING for online bipartite matching.** For `n` offline vertices labelled by `Fin n`,
including `n = 0`, RANKING is a probability distribution over deterministic online matchers:
it samples one permutation uniformly before any arrival and uses that fixed rank order
throughout. On each arrival it chooses the unmatched neighbour of smallest rank, or leaves
the arrival unmatched exactly when no free neighbour exists. The used-vertex history starts
empty and only adds the newly chosen vertex, preserving all earlier matches irrevocably.
Neighbour lists reveal only the current arrival and its predecessors; repetitions and their
order do not affect eligibility or rank comparisons.

Source: R. M. Karp, U. V. Vazirani and V. V. Vazirani, *An Optimal Algorithm for On-line
Bipartite Matching*, Proceedings of the 22nd ACM Symposium on Theory of Computing (STOC),
1990, Section 1, "The Ranking Algorithm". -/
theorem_wanted ranking_spec (n : ℕ) :
    ranking n = (rankLaw n).map matcher ∧
    (∀ rank : Equiv.Perm (Fin n), rankLaw n rank = (n.factorial : ℝ≥0∞)⁻¹) ∧
    (∀ rank : Equiv.Perm (Fin n), usedAfter rank [] = []) ∧
    (∀ (rank : Equiv.Perm (Fin n)) (history : List (List (Fin n)))
        (neighbors : List (Fin n)),
      usedAfter rank (history ++ [neighbors]) =
        match (matcher rank).choose history neighbors with
        | some v => v :: usedAfter rank history
        | none => usedAfter rank history) ∧
    (∀ (rank : Equiv.Perm (Fin n)) (history : List (List (Fin n)))
        (neighbors : List (Fin n)) (v : Fin n),
      (matcher rank).choose history neighbors = some v ↔
        v ∈ neighbors ∧ v ∉ usedAfter rank history ∧
          ∀ w ∈ neighbors, w ∉ usedAfter rank history → rank v ≤ rank w) ∧
    (∀ (rank : Equiv.Perm (Fin n)) (history : List (List (Fin n)))
        (neighbors : List (Fin n)),
      (matcher rank).choose history neighbors = none ↔
        ∀ v ∈ neighbors, v ∈ usedAfter rank history)

end Cslib.Algorithms.Lean.Online.Ranking
