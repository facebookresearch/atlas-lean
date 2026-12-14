/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LeftInvariantMeanFreeSubgroup

/-! # Tests for groups containing a free subgroup of rank two -/

open MetaMathlibExt

namespace MathlibExtTest.LeftInvariantMeanFreeSubgroup

-- The free group of rank two is its own top subgroup.
example : ¬ Nonempty (LeftInvariantMean (FreeGroup (Fin 2))) :=
  not_nonempty_leftInvariantMean_of_mulEquiv_freeGroup ⊤ ⟨Subgroup.topEquiv⟩

-- A product with a free factor of rank two contains it as a subgroup, the range of the first
-- inclusion.
example (K : Type) [Group K] : ¬ Nonempty (LeftInvariantMean (FreeGroup (Fin 2) × K)) :=
  not_nonempty_leftInvariantMean_of_mulEquiv_freeGroup (MonoidHom.inl (FreeGroup (Fin 2)) K).range
    ⟨(MonoidHom.ofInjective (f := MonoidHom.inl (FreeGroup (Fin 2)) K)
      fun a b h => by simpa using congrArg Prod.fst h).symm⟩

end MathlibExtTest.LeftInvariantMeanFreeSubgroup
