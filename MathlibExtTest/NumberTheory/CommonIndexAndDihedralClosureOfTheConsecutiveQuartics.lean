/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommonIndexAndDihedralClosureOfTheConsecutiveQuartics

open MetaMathlibExt Polynomial NumberField

example : Nonempty (((X * (X - 1) * (X - 2) * (X - 3) + C 6 : ℚ[X]).Gal) ≃* DihedralGroup 4) :=
  (consecutive_quartic_dihedral_normal_closure 1 (by decide)).2.2

example (K : Type*) [Field K] [NumberField K] (a : K) (ha : Algebra.adjoin ℚ {a} = ⊤)
    (h : a * (a - 1) * (a - 2) * (a - 3) + 216 = 0) (x : 𝓞 K)
    (hx : Algebra.adjoin ℚ {(x : K)} = ⊤) :
    12 ∣ (Algebra.adjoin ℤ {x}).toSubmodule.toAddSubgroup.index := by
  have root : a * (a - 1) * (a - 2) * (a - 3) + 6 ^ 3 = 0 := by norm_num; exact h
  have H := consecutive_quartic_splitting_and_common_index 3 (by decide) K a ha root
  rw [← H.2.2]
  exact Nat.setGcd_dvd_of_mem ⟨x, hx, rfl⟩
