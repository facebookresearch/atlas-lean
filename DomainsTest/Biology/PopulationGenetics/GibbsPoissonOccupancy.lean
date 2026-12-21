/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.GibbsPoissonOccupancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for occupancy sampling from Gibbs–Poisson abundance models

The occupied boxes of an occupancy vector; the negative binomial weights `φ_m = (m - 1)!`,
for which `σ_2(θ) = θ (θ + 1)`; and the Poisson weights (`φ_1 = 1`, `φ_m = 0` otherwise), for
which `σ_k(θ) = θ^k` and two balls fall into two boxes uniformly: the sample `(1, 1)` and one
occupied box each have probability `1/2`, and the number of occupied boxes has mean `3/2` and
variance `1/4`.
-/

@[expose] public section

open Finset PowerSeries MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.GibbsPoisson

namespace DomainsTest.Biology.PopulationGenetics.GibbsPoissonOccupancy

/-! ### Occupied boxes -/

-- The vector `(0, 2, 0, 1)` occupies its second and fourth boxes, with `2` and `1` balls.
example : occupied ![0, 2, 0, 1] = [2, 1] := by decide

example : occupiedCount ![0, 2, 0, 1] = 2 := by decide

example : (occupied ![0, 2, 0, 1]).length = occupiedCount ![0, 2, 0, 1] :=
  length_occupied _

-- `[2, 1]` is a composition of `3` and `[2, 0, 1]` is not.
example : IsComposition 3 [2, 1] := by decide

example : ¬IsComposition 3 [2, 0, 1] := by decide

/-! ### Negative binomial weights: the Ewens–Dirichlet case -/

-- `φ_m = (m - 1)!`, so that `φ(x) = -log (1 - x)`.
noncomputable def negBinWeights : ℕ → ℝ := fun m => ((m - 1).factorial : ℝ)

-- `σ_2(θ) = B_{2,1} θ + B_{2,2} θ^2 = φ_2 θ + φ_1^2 θ^2 = θ (θ + 1)`.
example (θ : ℝ) : sigma negBinWeights 2 θ = θ * (θ + 1) := by
  simp only [sigma, sum_range_succ, range_zero, sum_empty, zero_add,
    partialBellPolynomial_eq_coeff, coeff_weightSeries_pow_self]
  rw [pow_zero, coeff_one, pow_one, coeff_weightSeries]
  simp [negBinWeights, Nat.factorial]
  ring

/-! ### Poisson weights: uniform allocation -/

-- `φ_1 = 1` and `φ_m = 0` otherwise, so that `φ(x) = x`.
noncomputable def poissonWeights : ℕ → ℝ := fun m => if m = 1 then 1 else 0

theorem weightSeries_poissonWeights : weightSeries poissonWeights = X := by
  ext m
  rw [coeff_weightSeries, coeff_X]
  rcases m with _ | _ | m <;> simp [poissonWeights]

theorem sigma_poissonWeights (k : ℕ) (θ : ℝ) : sigma poissonWeights k θ = θ ^ k := by
  rw [sigma, sum_eq_single k]
  · rw [partialBellPolynomial_eq_coeff, weightSeries_poissonWeights, coeff_X_pow_self]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp
  · intro l _ hlk
    rw [partialBellPolynomial_eq_coeff, weightSeries_poissonWeights, coeff_X_pow,
      ite_eq_right (Ne.symm hlk)]
    ring
  · intro hk
    exact absurd (self_mem_range_succ k) hk

theorem poissonWeights_nonneg : ∀ m, 0 ≤ poissonWeights (m + 1) := by
  intro m
  unfold poissonWeights
  split_ifs <;> norm_num

theorem poissonWeights_one : 0 < poissonWeights 1 := by
  simp [poissonWeights]

theorem summable_poissonWeights :
    Summable fun m : ℕ => poissonWeights (m + 1) * (1 : ℝ) ^ (m + 1) / (m + 1).factorial := by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
  rw [mem_singleton] at hm
  simp [poissonWeights, hm]

-- The weights `θ^k x^k / k!` sum to `e^{θ x}`: here `∑_k 1/k! = e`.
example : HasSum (fun k => sigma poissonWeights k 1 * 1 ^ k / k.factorial)
    (Real.exp (1 * ∑' m : ℕ, poissonWeights (m + 1) * 1 ^ (m + 1) /
      (m + 1).factorial)) :=
  (occupancy_law_and_sufficiency poissonWeights_nonneg poissonWeights_one
    (θ := 1) (x := 1) one_pos one_pos summable_poissonWeights).1

-- Two balls in two boxes: the sample `(1, 1)` has probability `2!/σ_2(2) = 1/2`.
example : sampleLaw poissonWeights 1 1 2 2 {![1, 1]} = ENNReal.ofReal (1 / 2) := by
  rw [sampleLaw_singleton poissonWeights_nonneg poissonWeights_one one_pos one_pos
    summable_poissonWeights two_pos (by decide)]
  congr 1
  simp only [sigma_poissonWeights, Fin.prod_univ_two]
  norm_num

-- One occupied box out of two has probability `2 σ_2(1)/σ_2(2) = 1/2`.
example : (sampleLaw poissonWeights 1 1 2 2).real {v | occupiedCount v = 1} = 1 / 2 := by
  have h := occupancy_law_and_sufficiency poissonWeights_nonneg poissonWeights_one
      (θ := 1) (x := 1) one_pos one_pos summable_poissonWeights
  rw [(h.2.2.2 2 two_pos 2).2.1 two_pos 1]
  simp [sigma_poissonWeights]
  norm_num

-- The mean is `2 (1 - σ_2(1)/σ_2(2)) = 3/2`.
example : ∫ v, (occupiedCount v : ℝ) ∂(sampleLaw poissonWeights 1 1 2 2) = 3 / 2 := by
  have h := occupancy_law_and_sufficiency poissonWeights_nonneg poissonWeights_one
      (θ := 1) (x := 1) one_pos one_pos summable_poissonWeights
  rw [(h.2.2.2 2 two_pos 2).2.2.1]
  simp only [sigma_poissonWeights]
  norm_num

-- The variance is `2 (σ_2(1)/σ_2(2) + σ_2(0)/σ_2(2) - 2 (σ_2(1)/σ_2(2))^2) = 1/4`.
example : variance (fun v => (occupiedCount v : ℝ)) (sampleLaw poissonWeights 1 1 2 2) =
    1 / 4 := by
  have h := occupancy_law_and_sufficiency poissonWeights_nonneg poissonWeights_one
      (θ := 1) (x := 1) one_pos one_pos summable_poissonWeights
  rw [(h.2.2.2 2 two_pos 2).2.2.2.1]
  simp only [sigma_poissonWeights]
  norm_num

-- The generating function at `u = 1/2`: `u^2 + 2 u (1 - u) σ_2(1)/σ_2(2) = 3/8`.
example : ∫ v, (1 / 2 : ℝ) ^ occupiedCount v ∂(sampleLaw poissonWeights 1 1 2 2) =
    3 / 8 := by
  have h := occupancy_law_and_sufficiency poissonWeights_nonneg poissonWeights_one
      (θ := 1) (x := 1) one_pos one_pos summable_poissonWeights
  rw [(h.2.2.2 2 two_pos 2).1 two_pos (1 / 2)]
  simp [sum_range_succ, sigma_poissonWeights]
  norm_num

end DomainsTest.Biology.PopulationGenetics.GibbsPoissonOccupancy
