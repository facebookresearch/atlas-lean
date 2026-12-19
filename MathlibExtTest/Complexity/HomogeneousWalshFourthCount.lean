/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HomogeneousWalshFourthCount
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators symmDiff

/-- At `n = 3`, `k = 2` the fourth moment is `21`. -/
example : (𝔼 x, (∑ S ∈ (univ : Finset (Fin 3)).powersetCard 2, cubeChi 3 S x) ^ 4) = 21 := by
  rw [(homogeneous_walsh_fourth_count 3 2).1]
  have h : ∑ R : Finset (Fin 3),
      (((univ : Finset (Fin 3)).powersetCard 2).filter (fun S => (S ∆ R).card = 2)).card ^ 2
        = 21 := by decide
  exact_mod_cast h

/-- At `n = 3`, `k = 2` a singleton mask has count `0`. -/
example : (((univ : Finset (Fin 3)).powersetCard 2).filter
    (fun S => (S ∆ {0}).card = 2)).card = 0 :=
  (homogeneous_walsh_fourth_count 3 2).2.1 {0} (by simp)

/-- At `n = 3`, `k = 2` a two-element mask has count `2`. -/
example : (((univ : Finset (Fin 3)).powersetCard 2).filter
    (fun S => (S ∆ {0, 1}).card = 2)).card = 2 := by
  exact ((homogeneous_walsh_fourth_count 3 2).2.2 {0, 1} 1 (by decide) (by norm_num)).trans
    (by decide)

/-- An empty level (`k = 3 > n = 2`) has fourth moment `0`. -/
example : (𝔼 x, (∑ S ∈ (univ : Finset (Fin 2)).powersetCard 3, cubeChi 2 S x) ^ 4) = 0 := by
  rw [(homogeneous_walsh_fourth_count 2 3).1, powersetCard_eq_empty.mpr (by simp)]
  simp
