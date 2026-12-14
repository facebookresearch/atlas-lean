/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeSolubleGroup

/-!
# Tests for free soluble groups

The free soluble group of derived length at most `0` is trivial, and the image of a generator
of the free group is an element of the free soluble group.
-/

namespace MathlibExtTest.GroupTheory.FreeSolubleGroup

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted

-- With derived length at most `0`, the derived series stops at the whole group, so every element
-- is trivial.
example (r : ℕ) (x : FreeSolubleGroup r 0) : x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff g).2 (by simp)

-- A generator of the free group gives an element of the free soluble group.
example : FreeSolubleGroup 2 3 := (FreeGroup.of (0 : Fin 2) : FreeGroup (Fin 2))

end MathlibExtTest.GroupTheory.FreeSolubleGroup
