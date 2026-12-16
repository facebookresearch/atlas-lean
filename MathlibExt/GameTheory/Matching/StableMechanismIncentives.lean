/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Algebra.Group.End
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.Preorder.Finite
import MathlibExt.GameTheory.Matching.StableMechanismBlocking

/-!
# Incentives of the man-optimal stable mechanism

Truthful reporting is a dominant strategy for every man under a man-optimal stable mechanism.
The proof also gives weak Pareto optimality. If some men improve under another matching, a man
who does not improve forms a blocking pair for that matching.
-/

public section

namespace MathlibExt.GameTheory.Matching.StableMechanismIncentivesWanted

open MathlibExt.Combinatorics.Matching.GaleShapley
open MathlibExt.GameTheory.Matching.StableMechanism

set_option linter.unusedFintypeInType false in
/-- **Weak Pareto optimality of the man-optimal stable matching for the men** (Roth, *Math. Oper.
Res.* 7 (1982), Theorem 6). No perfect matching gives every man a partner he strictly prefers to
his partner in the man-optimal stable matching. The hypothesis `Nonempty M` excludes the empty
market, where "every man strictly prefers" holds vacuously. Roth's example after Corollary 5.1
shows that strong Pareto optimality fails. -/
theorem not_forall_lt_of_isManOptimalStable {M W : Type*} [Fintype M] [Fintype W]
    [Nonempty M] (mp : MPrefs M W) (wp : WPrefs M W) {μ : PerfectMatching M W}
    (hμ : IsManOptimalStable mp wp μ) (ν : PerfectMatching M W) :
    ¬ ∀ m, (mp m).lt (ν m) (μ m) := by
  intro hall
  obtain ⟨j, _, hj, _⟩ := exists_blockingPair_of_improvement hμ ν
    ⟨Classical.arbitrary M, hall _⟩
  exact hj (hall j)

set_option linter.unusedFintypeInType false in
/-- **Strategy-proofness of the man-optimal stable mechanism for the men** (Roth, *Math. Oper.
Res.* 7 (1982), Theorem 5; related conclusions of Dubins and Freedman are cited in its footnote
4). If a mechanism
`h` always returns the man-optimal stable matching of the stated profile, then truthful
revelation is a dominant strategy for every man. Roth states it for either side; this is the
men's side, the women's side being symmetric. Such mechanisms exist whenever the two sides have
the same size (`exists_isManOptimalStable`, and deferred acceptance on `Fin n`,
`Cslib.Algorithms.Lean.Matching.GaleShapley.exists_isManOptimalStable_mechanism`). -/
theorem isTruthfulDominantForMan_of_isManOptimalStable {M W : Type*} [Fintype M]
    [Fintype W] [DecidableEq M] (h : MatchingMechanism M W)
    (hh : ∀ mp wp, IsManOptimalStable mp wp (h mp wp)) (m : M) :
    IsTruthfulDominantForMan h m := by
  intro mp wp T gain
  let ν := h (Function.update mp m T) wp
  obtain ⟨j, w, hj, hm, hw⟩ := exists_blockingPair_of_improvement (hh mp wp) ν ⟨m, gain⟩
  have hne : j ≠ m := fun e => hj (e ▸ gain)
  apply (hh (Function.update mp m T) wp).1 j w
  exact ⟨by simpa [Function.update_of_ne hne] using hm, hw⟩

end MathlibExt.GameTheory.Matching.StableMechanismIncentivesWanted
