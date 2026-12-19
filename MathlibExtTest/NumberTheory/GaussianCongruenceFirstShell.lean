/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianCongruenceFirstShell
import Mathlib.Tactic

#print axioms MathlibExt.NumberTheory.gaussian_congruence_first_shell

namespace GaussianCongruenceFirstShellTest

open MathlibExt.NumberTheory

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

-- The case `p = 5`, `k = 2`, `(a, b) = (1, 2)`: here `2 ^ 2 = -1` and `2 = 2 * 1` modulo 5.
private theorem shell :
    (∀ x y : ℤ, (y : ZMod 5) = 2 * x → x ^ 2 + y ^ 2 < 5 → x = 0 ∧ y = 0) ∧
    (∀ x y : ℤ, (y : ZMod 5) = 2 * x ∧ x ^ 2 + y ^ 2 = 5 ↔
      (x, y) ∈ ({(1, 2), (-2, 1), (-1, -2), (2, -1)} : Finset (ℤ × ℤ))) ∧
    ∀ x y : ℤ, x ^ 2 + y ^ 2 = 5 → ((y : ZMod 5) = 2 * x ↔ ¬(y : ZMod 5) = -2 * x) := by
  simpa using gaussian_congruence_first_shell 5 (by decide) (2 : ZMod 5) (by decide) 1 2
    (by norm_num) (by decide)

-- The four shell points are distinct.
example : ({(1, 2), (-2, 1), (-1, -2), (2, -1)} : Finset (ℤ × ℤ)).card = 4 := by decide

-- Only the origin lies below squared length 5 in the chosen lattice; `(1, 2)` has squared
-- length exactly 5.
example (x y : ℤ) (h : (y : ZMod 5) = 2 * x) (s : x ^ 2 + y ^ 2 < 5) : x = 0 ∧ y = 0 :=
  shell.1 x y h s

example : ((2 : ℤ) : ZMod 5) = 2 * ((1 : ℤ) : ZMod 5) ∧ (1 : ℤ) ^ 2 + 2 ^ 2 = 5 :=
  (shell.2.1 1 2).mpr (by decide)

-- `(1, -2)` has squared length 5 but lies in the opposite slope `y = -2x`, not the chosen one.
example : ¬(((-2 : ℤ) : ZMod 5) = 2 * ((1 : ℤ) : ZMod 5)) ∧
    ((-2 : ℤ) : ZMod 5) = -2 * ((1 : ℤ) : ZMod 5) ∧
    ((1 : ℤ), (-2 : ℤ)) ∉ ({(1, 2), (-2, 1), (-1, -2), (2, -1)} : Finset (ℤ × ℤ)) := by
  have hn : ¬(((-2 : ℤ) : ZMod 5) = 2 * ((1 : ℤ) : ZMod 5)) :=
    fun h ↦ absurd ((shell.2.1 1 (-2)).mp ⟨h, by norm_num⟩) (by decide)
  exact ⟨hn, not_not.mp (mt (shell.2.2 1 (-2) (by norm_num)).mpr hn), by decide⟩

end GaussianCongruenceFirstShellTest
