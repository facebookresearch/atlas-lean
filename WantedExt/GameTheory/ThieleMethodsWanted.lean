/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-- For any real marginal weights, satisfaction from `r` approved representatives is the sum of
the first `r` weights, zero if `r = 0`. In Aziz et al.’s normalized rule these weights are
nonnegative and the first is one. -/
noncomputable def thieleSatisfaction (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, w j

/-- The total Thiele satisfaction of the voters with committee `W`. -/
noncomputable def thieleScore {V C : Type*} [Fintype V] [DecidableEq C]
    (w : ℕ → ℝ) (A : V → Finset C) (W : Finset C) : ℝ :=
  ∑ i, thieleSatisfaction w (A i ∩ W).card

/-- **Thiele methods for approval committee elections.** For finite voters `V`, finite
candidates `C`, approval ballots `A`, and `1 ≤ k ≤ |C|`, the method returns all size-`k`
committees maximizing the sum of voters' satisfaction. A weight sequence has nonnegative
real increments and first increment one. We use successor indexing: `w j` is the source's
`w_{j+1}`, so satisfaction at `r` is `∑ j < r, w j`.

Satisfaction is nondecreasing, with increments exactly `w`. Nonincreasing weights form the
subclass with diminishing marginal satisfaction (discrete concavity); this is an optional
condition. Increasing weights such as `w j = j + 1` are allowed. The special cases are AV
(constant weights one), Chamberlin–Courant (first weight one, the rest zero, maximizing the
number of voters with at least one approved representative), and PAV (reciprocal positive
integer weights). AV and PAV use the existing winner predicates underlying
`resoluteApprovalCommittee`; the general method retains every tied maximizer.

Sources: M. Lackner and P. Skowron, *Multi-Winner Voting with Approval Preferences*,
SpringerBriefs in Intelligent Systems (2023), arXiv:2007.01795; H. Aziz, M. Brill,
V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified Representation in Approval-Based
Committee Voting*, Social Choice and Welfare 48(2) (2017), arXiv:1407.8269, §2–2.1. -/
public def_wanted thieleApprovalCommittee {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] (A : V → Finset C) (k : ℕ) (hk₁ : 1 ≤ k)
    (hkC : k ≤ Fintype.card C) :
    {method : (ℕ → ℝ) → Set (Finset C) //
      (∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) → w 0 = 1 →
        (∀ W : Finset C, W ∈ method w ↔
          W.card = k ∧ ∀ W' : Finset C, W'.card = k →
            thieleScore w A W' ≤ thieleScore w A W) ∧
        (method w).Nonempty ∧
        Monotone (thieleSatisfaction w) ∧
        (∀ j : ℕ, thieleSatisfaction w (j + 1) - thieleSatisfaction w j = w j) ∧
        (Antitone w → Antitone (fun j : ℕ =>
          thieleSatisfaction w (j + 1) - thieleSatisfaction w j))) ∧
      method (fun _ => 1) = {W | IsAVCommittee A k W} ∧
      method (fun j => if j = 0 then 1 else 0) =
        {W | W.card = k ∧ ∀ W' : Finset C, W'.card = k →
          (Finset.univ.filter fun i => (A i ∩ W').Nonempty).card ≤
            (Finset.univ.filter fun i => (A i ∩ W).Nonempty).card} ∧
      method (fun j => 1 / ((j + 1 : ℕ) : ℝ)) = {W | IsPAVCommittee A k W}}

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
