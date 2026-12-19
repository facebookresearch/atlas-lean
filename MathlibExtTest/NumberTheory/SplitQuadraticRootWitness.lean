/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SplitQuadraticRootWitness
import Mathlib.Tactic.NormNum.Prime

/-! Example 4.5.4 of W. Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*
(§4.5, pp. 87–88): $a=69$ modulo $389$. The choices $z=24$ and $z=51$ give $-1$ and $239\alpha$,
the inverse of $239$ is $153$, and the square roots of $69$ are exactly $153$ and $-153$. -/

namespace MathlibExtTest.NumberTheory.SplitQuadraticRootWitness

open MathlibExt.NumberTheory

instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

example :
    let R := QuadraticAlgebra (ZMod 389) 69 0
    (⟨1, 24⟩ : R) ^ 194 = -1 ∧ (⟨1, 51⟩ : R) ^ 194 = ⟨0, 239⟩ ∧ (239 : ZMod 389) * 153 = 1 ∧
      ∀ r : ZMod 389, r ^ 2 = 69 ↔ r = 153 ∨ r = -153 := by
  decide +kernel

/-- The general theorem applied at $z=51$: the root $153$ is among the candidates. -/
example :
    let w := (⟨1, 51⟩ : QuadraticAlgebra (ZMod 389) 69 0) ^ ((389 - 1) / 2)
    (153 : ZMod 389) ∈ ({-w.re / w.im, (1 - w.re) / w.im, (-1 - w.re) / w.im} : Set (ZMod 389)) :=
  split_quadratic_root_witness 389 (by norm_num) 69 51 (by decide) (by decide +kernel) 153
    (by decide)

end MathlibExtTest.NumberTheory.SplitQuadraticRootWitness


#print axioms MathlibExt.NumberTheory.split_quadratic_root_witness
