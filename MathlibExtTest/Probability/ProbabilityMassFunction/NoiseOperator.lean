/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityMassFunction.NoiseOperator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped ENNReal

namespace MathlibExtTest.NoiseOperator

variable {B : Type*} [Fintype B] {n : ℕ}

-- With `ρ = 1` every coordinate is kept, so the noise operator is the identity.
theorem noiseOp_one (ν : PMF B) (g : (Fin n → B) → ℝ) (x : Fin n → B) :
    ν.noiseOp 1 g x = g x := by
  classical
  unfold PMF.noiseOp
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [hi]
  · simp

-- With `ρ = 0` every coordinate is redrawn, so `T₀ g x` is the mean of `g` under `ν^{⊗n}`,
-- whatever `x` is.
theorem noiseOp_zero (ν : PMF B) (g : (Fin n → B) → ℝ) (x : Fin n → B) :
    ν.noiseOp 0 g x = ∑ y, (ν.iidTuple n y).toReal * g y := by
  unfold PMF.noiseOp
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [PMF.iidTuple_apply, ENNReal.toReal_prod]

-- At `ρ = 1` the noise stability is the second moment `𝔼[g²]`.
example (ν : PMF B) (g : (Fin n → B) → ℝ) :
    ν.noiseStab 1 g = ∑ x, (ν.iidTuple n x).toReal * g x ^ 2 := by
  unfold PMF.noiseStab
  simp only [noiseOp_one, sq]

/-! One uniform bit and the `±1` function on it. -/

private noncomputable def coin : PMF Bool := PMF.uniformFintype Bool

private def chi (x : Fin 1 → Bool) : ℝ := if x 0 then 1 else -1

private theorem sum_fin_one (F : (Fin 1 → Bool) → ℝ) :
    ∑ x, F x = F (fun _ ↦ true) + F (fun _ ↦ false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) F (fun b ↦ F fun _ ↦ b)]
  · simp
  · intro x
    congr 1
    funext i
    fin_cases i
    rfl

private theorem coin_toReal (b : Bool) : (coin b).toReal = 1 / 2 := by
  simp [coin, PMF.uniformFintype_apply]

private theorem coin_iidTuple (x : Fin 1 → Bool) : (coin.iidTuple 1 x).toReal = 1 / 2 := by
  rw [PMF.iidTuple_apply, ENNReal.toReal_prod, Fin.prod_univ_one, coin_toReal]

-- The noise operator scales the `±1` function by `ρ`.
theorem noiseOp_chi (ρ : unitInterval) (x : Fin 1 → Bool) :
    coin.noiseOp ρ chi x = ρ * chi x := by
  unfold PMF.noiseOp
  rw [sum_fin_one]
  simp only [Fin.prod_univ_one, coin_toReal, chi]
  cases x 0 <;> simp

-- So its noise stability is `ρ`: for `0 < ρ < 1` it is strictly between the values `0` of a
-- function of mean zero at `ρ = 0` and `1` of a `±1` function at `ρ = 1`.
example (ρ : unitInterval) : coin.noiseStab ρ chi = ρ := by
  unfold PMF.noiseStab
  simp only [noiseOp_chi, coin_iidTuple]
  rw [sum_fin_one]
  simp [chi]
  ring

-- The single coordinate has influence `1` on the `±1` function: its variance.
example : coin.influence (0 : Fin 1) chi = 1 := by
  unfold PMF.influence
  simp only [coin_iidTuple, coin_toReal, Fintype.sum_bool]
  rw [sum_fin_one]
  simp [chi, Function.update_self]
  norm_num

-- A constant function has influence `0`.
example (c : ℝ) : coin.influence (0 : Fin 1) (fun _ ↦ c) = 0 := by
  unfold PMF.influence
  simp only [coin_iidTuple, coin_toReal, Fintype.sum_bool]
  rw [sum_fin_one]
  ring

end MathlibExtTest.NoiseOperator
