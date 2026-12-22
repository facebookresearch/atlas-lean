/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshCoefficientLatticeDiamond
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

/-- On the two-bit cube, the pair $(1/2,1/2)$ is attained by the characters $∅$ and $\{0\}$. -/
example : ∃ f : BoolCube 2 → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧
    boolFourierCoeff 2 f ∅ = 1/2 ∧ boolFourierCoeff 2 f {0} = 1/2 :=
  (walsh_coefficient_lattice_diamond (∅ : Finset (Fin 2)) {0} (by decide) (1/2) (1/2)).1.2
    ⟨2, by decide, 1, by decide, by norm_num, by norm_num⟩

/-- The pair $(1/4,1/4)$ lies inside the diamond but is not attained: $4(a+b)=2$ is not of the
form $4k-4$. -/
example : ¬ ∃ f : BoolCube 2 → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧
    boolFourierCoeff 2 f ∅ = 1/4 ∧ boolFourierCoeff 2 f {0} = 1/4 := by
  intro h
  obtain ⟨k, -, l, -, plus, -⟩ :=
    (walsh_coefficient_lattice_diamond (∅ : Finset (Fin 2)) {0} (by decide) (1/4) (1/4)).1.1 h
  norm_num at plus
  have hk : (4 * k : ℝ) = 6 := by linarith
  have hk' : 4 * k = 6 := by exact_mod_cast hk
  omega

/-- In dimension one, the signed vertex $(0,-1)$ is attained, with the count $k=0$ on the half
where the characters agree. -/
example : ∃ f : BoolCube 1 → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧
    boolFourierCoeff 1 f ∅ = 0 ∧ boolFourierCoeff 1 f {0} = -1 :=
  (walsh_coefficient_lattice_diamond (∅ : Finset (Fin 1)) {0} (by decide) 0 (-1)).1.2
    ⟨0, by decide, 1, by decide, by norm_num, by norm_num⟩
