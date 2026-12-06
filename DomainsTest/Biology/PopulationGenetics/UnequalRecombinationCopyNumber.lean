/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.UnequalRecombinationCopyNumber

@[expose] public section

open Finset Domains.Biology.PopulationGenetics.UnequalRecombinationCopyNumber

namespace DomainsTest.Biology.PopulationGenetics.UnequalRecombinationCopyNumber

/-- Two chromosomes with two copies each give one, two or three copies with probabilities
`1/4`, `1/2` and `1/4`. -/
example : trapezoid 2 2 1 = 1 / 4 ∧ trapezoid 2 2 2 = 1 / 2 ∧ trapezoid 2 2 3 = 1 / 4 ∧
    trapezoid 2 2 4 = 0 := by
  have h1 : #{b ∈ Icc 1 2 ×ˢ Icc 1 2 | b.1 + b.2 - 1 = 1} = 1 := by decide
  have h2 : #{b ∈ Icc 1 2 ×ˢ Icc 1 2 | b.1 + b.2 - 1 = 2} = 2 := by decide
  have h3 : #{b ∈ Icc 1 2 ×ˢ Icc 1 2 | b.1 + b.2 - 1 = 3} = 1 := by decide
  have h4 : #{b ∈ Icc 1 2 ×ˢ Icc 1 2 | b.1 + b.2 - 1 = 4} = 0 := by decide
  simp only [trapezoid, h1, h2, h3, h4]
  norm_num

/-- A point mass at two copies keeps mean two in every generation, for every recombination
probability in `[0, 1]`. -/
example (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℕ) :
    HasSum (fun y : ℕ => (y : ℝ) * (step r)^[t] (fun y => if y = 2 then 1 else 0) y) 2 := by
  obtain ⟨-, h2, -⟩ := neutral_copyNumber_distribution
  refine (h2 r hr0 hr1 _ (fun y => by positivity) (by simp) (hasSum_ite_eq 2 1) 2 ?_ t).2.2.2
  convert hasSum_ite_eq 2 (2 : ℝ) using 1
  funext y
  split_ifs with h <;> simp [h]

/-- The kernel `statDist 1` is fixed by the recursion with recombination probability `1 / 2`. -/
example : step (1 / 2) (statDist 1) = statDist 1 := by
  obtain ⟨-, -, h3, -⟩ := neutral_copyNumber_distribution
  exact (h3 1 one_pos).2.2.2.1 (1 / 2)

/-- A mean copy number of `2` pins `a` between `1` and `4 / 3`. -/
example : ∃ a : ℝ, 0 < a ∧ (Real.tanh (a / 2))⁻¹ = 2 ∧ 1 < a ∧ a < 4 / 3 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := neutral_copyNumber_distribution
  obtain ⟨a, ⟨ha, haE⟩, -⟩ := h4 2 one_lt_two
  obtain ⟨hlo, hhi⟩ := h5 a 2 ha haE
  exact ⟨a, ha, haE, by linarith, by norm_num at hhi; linarith⟩

/-- A diploid individual has at least two copies, and two copies exactly when both chromosomes
carry one. -/
example (a : ℝ) : ∑ q ∈ antidiagonal 1, statDist a q.1 * statDist a q.2 = 0 ∧
    ∑ q ∈ antidiagonal 2, statDist a q.1 * statDist a q.2 = statDist a 1 * statDist a 1 := by
  obtain ⟨-, -, -, -, -, h6⟩ := neutral_copyNumber_distribution
  refine ⟨by rw [h6]; norm_num, ?_⟩
  rw [h6]
  simp only [statDist, Nat.cast_ofNat, Nat.cast_one]
  rw [show -(a * 2) = -(a * 1) + -(a * 1) by ring, Real.exp_add]
  ring

end DomainsTest.Biology.PopulationGenetics.UnequalRecombinationCopyNumber
