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
`v(N) < ∑_S w(S) v(S)` (`not_exists_isCoreAllocation_iff_exists_balancedGap`). This is the
strict-gap form of the Bondareva–Shapley theorem, using `isBalanced_iff_forall_isBalancedWeights`.
It does not require nonnegative worths, monotonicity, superadditivity or cohesiveness. For costs
the inequality is reversed: costs can be shared within the cost core exactly when no balanced family
has weighted cost below the grand coalition's cost (Jain and Mahdian, Theorem 15.6).

## References

* O. N. Bondareva, Probl. Kibernet. 10 (1963), 119–139.
* L. S. Shapley, "On Balanced Sets and Cores", Naval Research Logistics Quarterly 14 (1967),
  453–460, DOI 10.1002/nav.3800140404.
* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  §13.3, Proposition 262.1.
* K. Jain and M. Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge University
  Press (2007), §15.2.1, Theorem 15.6, p. 388.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ApproximateCore

open Finset ShapleyValue BondarevaShapleyWanted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The core of `v` is empty exactly when some balanced family of coalition weights `w` gives the
coalitions a weighted worth strictly larger than the grand coalition's worth. -/
theorem not_exists_isCoreAllocation_iff_exists_balancedGap (v : CoopGame ι) :
    (¬ ∃ x, IsCoreAllocation v x) ↔
      ∃ w : Finset ι → ℝ, IsBalancedWeights w ∧
        v.charFun Set.univ < ∑ S : Finset ι, w S * v.charFun ↑S := by
  rw [bondareva_shapley, isBalanced_iff_forall_isBalancedWeights]
  push Not
  rfl

/-- If `w` is balanced and `v(N) < ∑_S w(S) v(S)`, no allocation `x` is in the core of `v`. -/
theorem not_isCoreAllocation_of_balancedGap {v : CoopGame ι} {w : Finset ι → ℝ}
    (hw : IsBalancedWeights w) (hgap : v.charFun Set.univ < ∑ S : Finset ι, w S * v.charFun ↑S)
    (x : ι → ℝ) : ¬ IsCoreAllocation v x :=
  fun hx => (not_exists_isCoreAllocation_iff_exists_balancedGap v).2 ⟨w, hw, hgap⟩ ⟨x, hx⟩

end MathlibExt.GameTheory.ApproximateCore
