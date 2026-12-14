/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlternatingNormalSubgroupContainingThreeCycle

/-!
# Tests for normal subgroups of `A_n` containing a 3-cycle

In `A_5` a normal subgroup containing a 3-cycle is the whole group.
-/

namespace MathlibExtTest.GroupTheory.AlternatingNormalSubgroupContainingThreeCycle

open MetaMathlibExt Equiv

example (N : Subgroup (alternatingGroup (Fin 5))) [N.Normal] (g : alternatingGroup (Fin 5))
    (hg : (g : Perm (Fin 5)).IsThreeCycle) (hgN : g ∈ N) : N = ⊤ :=
  (alternatingGroup_normal_eq_top_of_isThreeCycle_mem 5 le_rfl N g hg hgN).2

end MathlibExtTest.GroupTheory.AlternatingNormalSubgroupContainingThreeCycle
