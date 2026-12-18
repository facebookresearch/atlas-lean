/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.VirtualRackClassCount
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Algebra.VirtualRackClassCount

open Equiv MetaMathlibExt

/-- The unit `2` of `ZMod 5`, with inverse `3`. -/
private def two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

-- The isomorphism sends `(a, u)` to `T_{a,u}`: `T_{1,2}(3) = 7 = 2` in `ZMod 5`.
example : (dihedralAffineEquiv 5 ⟨Multiplicative.ofAdd 1, two⟩ : Perm (Quandle.Dihedral 5))
    (3 : ZMod 5) = (2 : ZMod 5) :=
  rfl

-- The isomorphism needs no hypothesis on `n`: for `n = 0` the quandle is the integers, and
-- `(0, -1)` goes to the reflection `x ↦ -x`.
example : (dihedralAffineEquiv 0 ⟨Multiplicative.ofAdd 0, -1⟩ : Perm (Quandle.Dihedral 0))
    (5 : ZMod 0) = (-5 : ZMod 0) :=
  rfl

-- The reflection `x ↦ -x` of the integers is an automorphism of `R_0`, so it is affine.
example : ∃ (a : ZMod 0) (u : (ZMod 0)ˣ),
    (show Perm (Quandle.Dihedral 0) from Equiv.neg ℤ) = dihedralAffinePerm 0 a u := by
  refine (mem_rackAut_dihedral_iff 0 _).1 ?_
  change ∀ x y : ℤ, -(2 * x - y) = 2 * -x - -y
  intro x y
  ring

-- On `R_2` every product is `x ◃ y = 2x - y = y`, so the swap of the two points is an
-- automorphism of `R_2`, hence affine.
example : ∃ (a : ZMod 2) (u : (ZMod 2)ˣ),
    (show Perm (Quandle.Dihedral 2) from (Equiv.swap 0 1 : Perm (ZMod 2))) =
      dihedralAffinePerm 2 a u := by
  refine (mem_rackAut_dihedral_iff 2 _).1 ?_
  change ∀ x y : ZMod 2, Equiv.swap (0 : ZMod 2) 1 (2 * x - y) =
    2 * Equiv.swap (0 : ZMod 2) 1 x - Equiv.swap (0 : ZMod 2) 1 y
  decide

-- That affine map is the translation `T_{1,1}`.
example : (show Perm (Quandle.Dihedral 2) from (Equiv.swap 0 1 : Perm (ZMod 2))) =
    dihedralAffinePerm 2 1 1 := by
  apply Equiv.ext
  change ∀ x : ZMod 2, Equiv.swap (0 : ZMod 2) 1 x = 1 + 1 * x
  decide

-- The class counts `v(R_1), …, v(R_4)` are `1, 2, 3, 5`.
example : virtualRackClassCount (Quandle.Dihedral 1) = 1 := by
  have h := virtualRackClassCount_dihedral 1 (by norm_num)
  have hdivisors : (1 : ℕ).divisors = {1} := by decide
  norm_num [hdivisors] at h
  exact_mod_cast h

example : virtualRackClassCount (Quandle.Dihedral 2) = 2 := by
  have h := virtualRackClassCount_dihedral 2 (by norm_num)
  have hdivisors : (2 : ℕ).divisors = {1, 2} := by decide
  have hφ₂ : (2 : ℕ).totient = 1 := by decide
  norm_num [hdivisors, hφ₂] at h
  exact_mod_cast h

example : virtualRackClassCount (Quandle.Dihedral 3) = 3 := by
  have h := virtualRackClassCount_dihedral 3 (by norm_num)
  have hdivisors : (3 : ℕ).divisors = {1, 3} := by decide
  have hφ₃ : (3 : ℕ).totient = 2 := by decide
  norm_num [hdivisors, hφ₃] at h
  exact_mod_cast h

example : virtualRackClassCount (Quandle.Dihedral 4) = 5 := by
  have h := virtualRackClassCount_dihedral 4 (by norm_num)
  have hdivisors : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hφ₂ : (2 : ℕ).totient = 1 := by decide
  have hφ₄ : (4 : ℕ).totient = 2 := by decide
  norm_num [hdivisors, hφ₂, hφ₄] at h
  exact_mod_cast h

-- The class count of any rack is the class number of its automorphism group.
example : virtualRackClassCount (Quandle.Dihedral 3) =
    Nat.card (ConjClasses (rackAut (Quandle.Dihedral 3))) :=
  virtualRackClassCount_eq_card_conjClasses _

end MathlibExtTest.Algebra.VirtualRackClassCount
