/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.FreeGroupHyperbolic
public import MathlibExt.GroupTheory.HyperbolicGroupFinitelyPresented

/-!
# Basic theorems on word-hyperbolic groups

Statements from M. Gromov, *Hyperbolic groups*, in Essays in Group Theory (S. M. Gersten, ed.),
Math. Sci. Res. Inst. Publ. 8, Springer (1987), 75-263, §1.1.D, §1.4 and §2.1-2.3, for
`Group.IsHyperbolic` (some finite generating family has a hyperbolic word metric).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.HyperbolicGroupWanted

/-- **Hyperbolicity does not depend on the finite generating set** (Gromov, *Hyperbolic groups*,
1987, Corollary 2.3.E). If `G` is word-hyperbolic, then the word metric of every finite generating
family of `G` is `δ`-hyperbolic for some `δ` (depending on the family). -/
theorem_wanted isDeltaHyperbolic_of_isHyperbolic {G ι : Type*} [Group G] [Finite ι]
    (h : Group.IsHyperbolic G) (P : Group.Generators G ι) :
    ∃ δ : ℝ, @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ

end MathlibExt.GroupTheory.HyperbolicGroupWanted
