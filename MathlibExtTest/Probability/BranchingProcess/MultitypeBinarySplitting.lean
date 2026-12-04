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

end MathlibExtTest.Probability.BranchingProcess.MultitypeBinarySplitting
