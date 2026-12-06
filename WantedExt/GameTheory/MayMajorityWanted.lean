/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Basic

namespace MetaMathlibExt

open scoped BigOperators

local notation "Vote" => Set.Icc (-1 : ℤ) 1

/-- **May's characterization of simple majority.** On a finite, possibly empty electorate,
a total decision rule on ternary profiles is anonymous, neutral, and positively responsive
if and only if every decision is the sign of the sum of the votes. The votes and decisions
`1`, `-1`, and `0` represent preference for the first alternative, preference for the second,
and indifference, respectively. Totality is May's always-decisiveness condition and permits ties.

Positive responsiveness allows several entries to increase, with none decreasing, whenever
the original decision is `0` or `1`. For finite electorates this is equivalent to May's
single-entry formulation, by increasing the entries one at a time.

Source: K. O. May, *A Set of Independent Necessary and Sufficient Conditions for Simple
Majority Decision*, Econometrica 20(4) (1952), 680–684, Conditions I–IV and the Theorem,
pp. 681–682. -/
public theorem_wanted may_majority_iff (Voter : Type*) [Fintype Voter]
    (D : (Voter → Vote) → Vote) :
    ((∀ (d : Voter → Vote) (σ : Equiv.Perm Voter), D (d ∘ σ) = D d) ∧
      (∀ d : Voter → Vote,
        (D (fun i => ⟨-(d i : ℤ), Int.neg_le_neg (d i).2.2,
          by simpa only [Int.neg_neg] using Int.neg_le_neg (d i).2.1⟩) : ℤ) = -(D d : ℤ)) ∧
      (∀ (d d' : Voter → Vote), 0 ≤ (D d : ℤ) →
        (∀ i, (d i : ℤ) ≤ (d' i : ℤ)) →
        (∃ i, (d i : ℤ) < (d' i : ℤ)) → (D d' : ℤ) = 1)) ↔
      ∀ d : Voter → Vote, (D d : ℤ) = Int.sign (∑ i, (d i : ℤ))

end MetaMathlibExt
