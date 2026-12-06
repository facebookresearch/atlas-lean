/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Defs
public import MathlibExt.GroupTheory.LeftInvariantMean

@[expose] public section

namespace MetaMathlibExt

/-- **Subgroups inherit left-invariant means.** If a group $G$ admits a left-invariant mean,
then every subgroup $H ≤ G$ admits a left-invariant mean.

Source: Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
Proposition 2.1.16(1). -/
theorem_wanted nonempty_leftInvariantMean_subgroup (G : Type*) [Group G] (H : Subgroup G)
    (hG : Nonempty (LeftInvariantMean G)) : Nonempty (LeftInvariantMean H)

end MetaMathlibExt

end
