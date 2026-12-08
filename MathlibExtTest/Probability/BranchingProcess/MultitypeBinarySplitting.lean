/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeBinarySplitting
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Topology Set MathlibExt.Probability.MultitypeGaltonWatson
open scoped ENNReal

namespace MathlibExtTest.Probability.BranchingProcess.MultitypeBinarySplitting

/-! ### One type -/

/-- Non-vacuity witness: one type splitting with probability `ρ ∈ [0, 1]` is a binary splitting. -/
theorem isBinarySplitting_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    IsBinarySplitting (fun _ : Fin 1 => ρ) (fun _ _ _ => 1) where
  rho_nonneg _ := h0
  rho_le_one _ := h1
  pair_nonneg _ _ _ := zero_le_one
  sum_pair _ := by simp

/-- Its generating function is `1 - ρ + ρ s²`. -/
example (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {s : Fin 1 → ℝ} (hs : 0 ≤ s) :
    genFun (binaryOffspring (fun _ => ρ) (fun _ _ _ => 1)) s 0 = 1 - ρ + ρ * s 0 ^ 2 := by
  rw [genFun_binaryOffspring (isBinarySplitting_one h0 h1) hs]
  simp [sq]

/-- Its mean offspring number is `2ρ`. -/
example (ρ : ℝ) (v : Fin 1 → ℝ) :
    binaryMean (fun _ => ρ) (fun _ _ _ => 1) v 0 = 2 * ρ * v 0 := by
  simp [binaryMean]
  ring

/-- Supercritical splitting (`ρ = 3/4`, mean `3/2`) survives with positive probability. -/
example : extinctionProb (binaryOffspring (fun _ : Fin 1 => (3 / 4 : ℝ)) (fun _ _ _ => 1)) 0 < 1 :=
  extinctionProb_lt_one_of_le_binaryMean (isBinarySplitting_one (by norm_num) (by norm_num))
    (v := fun _ => 1) (fun _ => zero_le_one) (r := 5 / 4) (by norm_num)
    (fun _ => by simp [binaryMean]; norm_num) 0 zero_lt_one

/-- Subcritical splitting (`ρ = 1/4`, mean `1/2`) dies out almost surely. -/
example : extinctionProb (binaryOffspring (fun _ : Fin 1 => (1 / 4 : ℝ)) (fun _ _ _ => 1)) 0 = 1 :=
  extinctionProb_eq_one_of_binaryMean_le (isBinarySplitting_one (by norm_num) (by norm_num))
    (v := fun _ => 1) (fun _ => zero_le_one) (fun _ _ => by simp [binaryMean]; norm_num)
    (fun _ _ => Or.inl (by simp [binaryMean]; norm_num))
    (fun _ _ _ _ _ => ⟨fun h => absurd h one_ne_zero, fun h => absurd h one_ne_zero⟩) 0
    zero_lt_one

/-- Critical splitting (`ρ = 1/2`, mean `1`) dies out almost surely: a type that can split into
two of its own type replaces the strict inequality. -/
example : extinctionProb (binaryOffspring (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ _ _ => 1)) 0 = 1 :=
  extinctionProb_eq_one_of_binaryMean_le (isBinarySplitting_one (by norm_num) (by norm_num))
    (v := fun _ => 1) (fun _ => zero_le_one) (fun _ _ => by simp [binaryMean]; norm_num)
    (fun _ _ => Or.inr (by norm_num))
    (fun _ _ _ _ _ => ⟨fun h => absurd h one_ne_zero, fun h => absurd h one_ne_zero⟩) 0
    zero_lt_one

/-! ### Mean offspring matrix -/

/-- With one type, the mean offspring matrix entry is `2ρ`. -/
example : meanMatrix (binaryOffspring (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ _ _ => 1)) 0 0 = 1 := by
  rw [meanMatrix_binaryOffspring (isBinarySplitting_one (by norm_num) (by norm_num))]
  norm_num

/-! ### Two types: a type that dies out because the type it produces does -/

/-- Type `0` splits with probability `1/2`, into a type-`0` and a type-`1` individual; type `1`
never splits. -/
noncomputable def ρ₂ : Fin 2 → ℝ := ![1 / 2, 0]

/-- A splitting individual of type `i` has children of types `i` and `1`. -/
def K₂ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k => if j = i ∧ k = 1 then 1 else 0

/-- Non-vacuity witness with two types. -/
theorem isBinarySplitting_two : IsBinarySplitting ρ₂ K₂ where
  rho_nonneg i := by fin_cases i <;> norm_num [ρ₂]
  rho_le_one i := by fin_cases i <;> norm_num [ρ₂]
  pair_nonneg i j k := by unfold K₂; split_ifs <;> norm_num
  sum_pair i := by fin_cases i <;> simp only [K₂, Fin.sum_univ_two] <;> norm_num

/-- Type `1` is sterile, so it dies out. -/
theorem extinctionProb_two_one : extinctionProb (binaryOffspring ρ₂ K₂) 1 = 1 := by
  have := isBinarySplitting_two.isProbabilityMeasure
  have hq := extinctionProb_mem_Icc (binaryOffspring ρ₂ K₂)
  have hfix := congrFun (genFun_extinctionProb (binaryOffspring ρ₂ K₂)) 1
  rw [genFun_binaryOffspring isBinarySplitting_two hq.1] at hfix
  simp only [ρ₂, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, zero_mul,
    add_zero] at hfix
  exact hfix.symm

/-- Type `0` dies out: with `v = (1, 0)`, `(M v) 0 = 1/2 < v 0`, and the type `1` that it produces
dies out (`extinctionProb_two_one`), so the last condition of the criterion is not vacuous. -/
example : extinctionProb (binaryOffspring ρ₂ K₂) 0 = 1 := by
  refine extinctionProb_eq_one_of_binaryMean_le isBinarySplitting_two (v := ![1, 0])
    (fun j => by fin_cases j <;> norm_num) (fun i hi => ?_) (fun i hi => Or.inl ?_)
    (fun i j k hi _ => ⟨fun hj => ?_, fun hk => ?_⟩) 0 (by norm_num)
  · fin_cases i
    · norm_num [binaryMean, ρ₂, K₂, Fin.sum_univ_two]
    · norm_num at hi
  · fin_cases i
    · norm_num [binaryMean, ρ₂, K₂, Fin.sum_univ_two]
    · norm_num at hi
  · fin_cases j
    · norm_num at hj
    · exact extinctionProb_two_one
  · fin_cases k
    · norm_num at hk
    · exact extinctionProb_two_one

end MathlibExtTest.Probability.BranchingProcess.MultitypeBinarySplitting
