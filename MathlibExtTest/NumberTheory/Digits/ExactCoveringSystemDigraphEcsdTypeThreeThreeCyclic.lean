/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeThreeCyclic

/-! # Tests for cyclic vertices of `G(-2n + 1, -2n + a)` for `a ≡ 2 mod 3` -/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeThreeCyclic

open MetaMathlibExt Relation

-- For `a = 2`, the vertex `1` is cyclic.
example : TransGen (ecsdAdj ![-2, -2] ![1, (2 : ℤ)]) 1 1 :=
  (ecsd_type_three_three_cyclic 2 ⟨1, rfl⟩ (by decide)).1 1
    (Or.inl ⟨le_refl _, by norm_num, by norm_num⟩)

-- For `a = 8`, the vertex `5` is cyclic.
example : TransGen (ecsdAdj ![-2, -2] ![1, (8 : ℤ)]) 5 5 :=
  (ecsd_type_three_three_cyclic 8 ⟨4, rfl⟩ (by decide)).1 5
    (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)

-- For `a = -4`, the vertex `-3` is cyclic.
example : TransGen (ecsdAdj ![-2, -2] ![1, (-4 : ℤ)]) (-3) (-3) :=
  (ecsd_type_three_three_cyclic (-4) ⟨-2, by norm_num⟩ (by decide)).1 (-3)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩)

-- For `a = -4`, the vertex `2` is cyclic.
example : TransGen (ecsdAdj ![-2, -2] ![1, (-4 : ℤ)]) 2 2 :=
  (ecsd_type_three_three_cyclic (-4) ⟨-2, by norm_num⟩ (by decide)).1 2
    (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩)

-- For `a = 8`, every residue class modulo `7` contains a cyclic vertex.
example : ∃ m : ℤ, TransGen (ecsdAdj ![-2, -2] ![1, (8 : ℤ)]) m m ∧ m ≡ 100 [ZMOD |8 - 1|] :=
  (ecsd_type_three_three_cyclic 8 ⟨4, rfl⟩ (by decide)).2.1 100

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeThreeCyclic
