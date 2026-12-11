/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdPathLengthToASubOne

/-!
# Tests for shortest walks to `±(a - 1)` in `G(-2n + 1, -2n + a)`
-/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdPathLengthToASubOne

open MetaMathlibExt

-- With `m = 2` and `a = 10 = 1 + 3 ^ 2`, `a - 1 = 9` is a `9`-descendant of `0`.
example : IsKDescendant (ecsdAdj ![-2, -2] ![1, 10]) 9 0 9 :=
  (ecsd_path_length_to_a_sub_one 2 (by decide) 10 (Or.inl rfl)).1.1

-- With `m = 2` and `a = 10`, `-(a - 1) = -9` is a `9`-descendant of `0`.
example : IsKDescendant (ecsdAdj ![-2, -2] ![1, 10]) 9 0 (-9) :=
  (ecsd_path_length_to_a_sub_one 2 (by decide) 10 (Or.inl rfl)).2.1

-- Minimality for `a = 10`: `9` is not reachable in `8` steps.
example : ¬ IsKDescendant (ecsdAdj ![-2, -2] ![1, 10]) 8 0 9 := by
  intro h
  have hmem : 8 ∈ {k : ℕ | IsKDescendant (ecsdAdj ![-2, -2] ![1, 10]) k 0 (10 - 1)} := h
  have hle := (ecsd_path_length_to_a_sub_one 2 (by decide) 10 (Or.inl rfl)).1.2 hmem
  omega

-- With `m = 2` and `a = -8 = 1 - 3 ^ 2`, `a - 1 = -9` is a `9`-descendant of `0`.
example : IsKDescendant (ecsdAdj ![-2, -2] ![1, -8]) 9 0 (-9) :=
  (ecsd_path_length_to_a_sub_one 2 (by decide) (-8) (Or.inr rfl)).1.1

-- With `m = 2` and `a = -8`, `-(a - 1) = 9` is a `9`-descendant of `0`.
example : IsKDescendant (ecsdAdj ![-2, -2] ![1, -8]) 9 0 9 :=
  (ecsd_path_length_to_a_sub_one 2 (by decide) (-8) (Or.inr rfl)).2.1

-- Minimality for `a = -8`: `-9` is not reachable in `8` steps.
example : ¬ IsKDescendant (ecsdAdj ![-2, -2] ![1, -8]) 8 0 (-9) := by
  intro h
  have hmem : 8 ∈ {k : ℕ | IsKDescendant (ecsdAdj ![-2, -2] ![1, -8]) k 0 (-8 - 1)} := h
  have hle := (ecsd_path_length_to_a_sub_one 2 (by decide) (-8) (Or.inr rfl)).1.2 hmem
  omega

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdPathLengthToASubOne
