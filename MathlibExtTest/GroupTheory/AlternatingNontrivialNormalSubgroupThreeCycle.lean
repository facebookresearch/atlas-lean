/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlternatingNontrivialNormalSubgroupThreeCycle

/-!
# Tests for nontrivial normal subgroups of `A_n` containing a 3-cycle

In `A_6` every nontrivial normal subgroup contains a 3-cycle; so does `A_6` itself.
-/

namespace MathlibExtTest.GroupTheory.AlternatingNontrivialNormalSubgroupThreeCycle

open MetaMathlibExt Equiv

example (N : Subgroup (alternatingGroup (Fin 6))) [N.Normal] (hN : N ≠ ⊥) :
    ∃ g ∈ N, (g : Perm (Fin 6)).IsThreeCycle :=
  exists_isThreeCycle_mem_of_normal_ne_bot 6 (by norm_num) N hN

example : ∃ g ∈ (⊤ : Subgroup (alternatingGroup (Fin 6))), (g : Perm (Fin 6)).IsThreeCycle :=
  exists_isThreeCycle_mem_of_normal_ne_bot 6 (by norm_num) ⊤ top_ne_bot

end MathlibExtTest.GroupTheory.AlternatingNontrivialNormalSubgroupThreeCycle
