/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore

/-!
# Balanced certificates for an empty core, worth orientation

For a game of worths `v`, exactly one of two things holds: some allocation is in the core, or some
balanced family of coalition weights `w` has a *positive balanced gap*
`v(N) < ∑_S w(S) v(S)` (`not_exists_isCoreAllocation_iff_exists_balancedGap`). The first form,
`exists_isCoreAllocation_iff_forall_isBalancedWeights`, is the Bondareva–Shapley theorem stated
with `IsBalancedWeights`. Neither statement assumes nonnegative worths, monotonicity,
superadditivity or cohesiveness. In cost orientation the same dichotomy is Jain and Mahdian's
Theorem 15.6: costs can be shared within the cost core exactly when no balanced family has
weighted cost below the grand coalition's cost.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  §13.3, Proposition 262.1.
* K. Jain and M. Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge University
  Press (2007), §15.2.1, Theorem 15.6.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ApproximateCore

open Finset ShapleyValue BondarevaShapleyWanted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The core is nonempty exactly when no balanced family beats the grand coalition**
(Osborne and Rubinstein 1994, Proposition 262.1, stated with `IsBalancedWeights`). -/
theorem exists_isCoreAllocation_iff_forall_isBalancedWeights (v : CoopGame ι) :
    (∃ x, IsCoreAllocation v x) ↔
      ∀ w : Finset ι → ℝ, IsBalancedWeights w →
        ∑ S : Finset ι, w S * v.charFun ↑S ≤ v.charFun Set.univ :=
  (bondareva_shapley v).trans (isBalanced_iff_forall_isBalancedWeights v)

/-- **No core allocation iff a positive balanced gap.** The core of `v` is empty exactly when some
balanced family of coalition weights `w` gives the coalitions a weighted worth larger than the
grand coalition's worth, `v(N) < ∑_S w(S) v(S)`. An equality gap is not a certificate. -/
theorem not_exists_isCoreAllocation_iff_exists_balancedGap (v : CoopGame ι) :
    (¬ ∃ x, IsCoreAllocation v x) ↔
      ∃ w : Finset ι → ℝ, IsBalancedWeights w ∧
        v.charFun Set.univ < ∑ S : Finset ι, w S * v.charFun ↑S := by
  rw [exists_isCoreAllocation_iff_forall_isBalancedWeights]
  push Not
  rfl

/-- A positive balanced gap rules out every core allocation. -/
theorem not_isCoreAllocation_of_balancedGap {v : CoopGame ι} {w : Finset ι → ℝ}
    (hw : IsBalancedWeights w) (hgap : v.charFun Set.univ < ∑ S : Finset ι, w S * v.charFun ↑S)
    (x : ι → ℝ) : ¬ IsCoreAllocation v x :=
  fun hx => (not_exists_isCoreAllocation_iff_exists_balancedGap v).2 ⟨w, hw, hgap⟩ ⟨x, hx⟩

end MathlibExt.GameTheory.ApproximateCore
