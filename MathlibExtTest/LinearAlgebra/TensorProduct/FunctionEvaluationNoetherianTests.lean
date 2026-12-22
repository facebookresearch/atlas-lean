/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationNoetherian
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Tests with nonprojective coefficients over a Noetherian base

The coefficient algebra is `(ℤ/2) × (ℤ/2)` over `ℤ`. Its two coordinate vectors
sum to the unit. This relation gives two presentations of one tensor with distinct
values at points of the infinite point type `ℕ`.
-/

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationNoetherianTest

private abbrev B := ZMod 2 × ZMod 2
private abbrev S : Subalgebra ℤ (ℕ → ℤ) := ⊤

local instance (priority := 2000) : Module ℤ B := Algebra.toModule
local instance (priority := 2000) : Module ℤ S := Algebra.toModule

private def left : B := (1, 0)
private def right : B := (0, 1)

private theorem left_add_right : left + right = (1 : B) := by
  apply Prod.ext <;> simp [left, right]

private theorem two_smul_left : (2 : ℤ) • left = 0 := by
  rw [Algebra.smul_def]
  change ((2 : ZMod 2) * 1, (2 : ZMod 2) * 0) = (0, 0)
  have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  simp only [h, zero_mul]

example : ¬ Module.Projective ℤ B := by
  intro hp
  obtain ⟨F, _, _, _, incl, proj, hsplit⟩ := Module.Projective.iff_split.mp hp
  have hl : (2 : ℤ) • incl left = 0 := by rw [← map_smul, two_smul_left, map_zero]
  have hz := (smul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp hl
  have hinj := LinearMap.injective_of_comp_eq_id _ _ hsplit
  have hleft : left = 0 := hinj (hz.trans (map_zero incl).symm)
  exact one_ne_zero (congrArg Prod.fst hleft)

private def atZero : S := ⟨fun n ↦ if n = 0 then 1 else 0, trivial⟩
private def offZero : S := ⟨fun n ↦ if n = 0 then 0 else 1, trivial⟩

private def sample : S ⊗[ℤ] B := atZero ⊗ₜ[ℤ] (1 : B) + offZero ⊗ₜ[ℤ] right
private def other : S ⊗[ℤ] B := atZero ⊗ₜ[ℤ] left + (atZero + offZero) ⊗ₜ[ℤ] right

example : S.tensorEvalPi B sample 0 = (1 : B) ∧ S.tensorEvalPi B sample 7 = right := by
  constructor <;> simp [sample, atZero, offZero]

example : S.tensorEvalPi B sample 0 ≠ S.tensorEvalPi B sample 7 := by
  intro h
  have hv : (1 : B) = right := by simpa [sample, atZero, offZero] using h
  exact one_ne_zero (congrArg Prod.fst hv)

example : sample = other := by
  apply Subalgebra.tensorEvalPi_top_injective_of_isNoetherianRing ℤ B ℕ
  funext n
  by_cases hn : n = 0 <;> simp [sample, other, atZero, offZero, hn, left_add_right]

end FunctionEvaluationNoetherianTest
