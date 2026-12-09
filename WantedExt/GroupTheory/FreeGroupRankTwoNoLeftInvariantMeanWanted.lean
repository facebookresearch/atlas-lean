/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.LeftInvariantMean

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupRankTwoNoLeftInvariantMeanWanted

/-- The free group on two generators admits no left-invariant mean.

Source: Clara Löh, *Group Cohomology*, Universität Regensburg, summer semester 2019,
version of July 30, 2019, Example 2.1.15. -/
public theorem_wanted freeGroupRankTwo_no_leftInvariantMean :
    ¬ Nonempty (MetaMathlibExt.LeftInvariantMean (FreeGroup (Fin 2)))

end MathlibExt.GroupTheory.FreeGroupRankTwoNoLeftInvariantMeanWanted
