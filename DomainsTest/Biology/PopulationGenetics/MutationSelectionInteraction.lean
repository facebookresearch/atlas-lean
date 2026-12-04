/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MutationSelectionInteraction
import Mathlib.Tactic

/-!
# Tests for the mutation–selection equation with pairwise interaction

Concrete values of `criticalRate`, `yMinus`, `yPlus` and `genotypeFitness`; a parameter point in
each of the regions `Θ₁`, `Θ₂ᵃ`, `Θ₂ᵇ`, `Θ₃`, and the source's cooperative-branching case
`s = 0`, `u = 1`, where `Θ₂ᵃ` is empty; a constant solution at the equilibrium `1`, as a witness
that `IsSolution` is satisfiable; and `equilibria_and_convergence` applied in the bistable case
`s = 0`, `γ = 1`, `u = 2/9`, where `ȳ₋ = 1/3` and `ȳ₊ = 2/3`.
-/

open Set Filter Topology

namespace DomainsTest.Biology.PopulationGenetics.MutationSelectionInteraction

open Domains.Biology.PopulationGenetics.MutationSelectionInteraction

-- `u⋆ = 1/4` for `s = 0`, `γ = 1`.
example : criticalRate 0 1 = 1 / 4 := by norm_num [criticalRate]

-- `u⋆ = (1/2) (5/4)² = 25/32` for `s = 1/2`, `γ = 2`.
example : criticalRate (1 / 2) 2 = 25 / 32 := by norm_num [criticalRate]

-- For `s = 0`, `γ = 1`, `u = 2/9` the discriminant is `1/9`, so `ȳ₋ = 1/3` and `ȳ₊ = 2/3`.
theorem sqrt_discriminant : √(((1 : ℝ) + 0) ^ 2 - 4 * (2 / 9) * 1) = 1 / 3 := by
  rw [show ((1 : ℝ) + 0) ^ 2 - 4 * (2 / 9) * 1 = (1 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem yMinus_example : yMinus 0 1 (2 / 9) = 1 / 3 := by
  rw [yMinus, sqrt_discriminant]
  norm_num

theorem yPlus_example : yPlus 0 1 (2 / 9) = 2 / 3 := by
  rw [yPlus, sqrt_discriminant]
  norm_num

-- The genotype fitnesses for `s = 1/10`, `γ = 1/5`.
example : genotypeFitness (1 / 10) (1 / 5) 0 0 = 7 / 5 ∧
    genotypeFitness (1 / 10) (1 / 5) 0 1 = 11 / 10 ∧
    genotypeFitness (1 / 10) (1 / 5) 1 0 = 11 / 10 ∧ genotypeFitness (1 / 10) (1 / 5) 1 1 = 1 := by
  norm_num [genotypeFitness]

-- The field at `y = 1/2` for `s = 1`, `γ = 2`, `u = 1`, `ν₀ = 1/4`:
-- `-(1/4) (1 + 1) + (3/4) (1/2) - (1/4) (1/2) = -1/4`.
example : field 1 2 1 (1 / 4) (1 / 2) = -1 / 4 := by norm_num [field]

-- One parameter point in each region.
example : ThetaOne 0 1 1 := Or.inl (by norm_num [criticalRate])

example : ThetaOne 2 1 2 := Or.inr ⟨by norm_num, le_rfl, by norm_num [criticalRate]⟩

example : ThetaTwoA 1 1 (1 / 2) := Or.inl (by norm_num)

example : ThetaTwoA (1 / 2) 1 (1 / 2) := Or.inr ⟨rfl, by norm_num⟩

example : ThetaTwoB 0 1 (1 / 4) := ⟨by norm_num, by norm_num [criticalRate]⟩

example : ThetaThree 0 1 (2 / 9) := ⟨by norm_num, by norm_num [criticalRate], by norm_num⟩

-- The source's cooperative-branching case `s = 0`, `u = 1` (its Remark 2.5): `Θ₂ᵃ` is empty.
example (γ : ℝ) : ¬ ThetaTwoA 0 γ 1 := by
  rintro (h | ⟨h, -⟩) <;> norm_num at h

-- The constant `1` solves the equation for `ν₀ = 0`: `IsSolution` is satisfiable.
theorem isSolution_const_one (s γ u : ℝ) : IsSolution s γ u 0 fun _ => 1 := fun t _ => by
  simpa [field_zero_one] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)

-- In the bistable case `s = 0`, `γ = 1`, `u = 2/9` (region `Θ₃`), solutions exist from every
-- `y₀ ∈ [0, 1]`; those from `[0, 2/3)` tend to `1/3`, the one from `2/3` stays there, and those
-- from `(2/3, 1]` tend to `1`.
example : (∃ y, IsSolution 0 1 (2 / 9) 0 y ∧ y 0 = 1 / 2) ∧
    (∀ y, IsSolution 0 1 (2 / 9) 0 y → y 0 = 1 / 2 → Tendsto y atTop (𝓝 (1 / 3))) ∧
    (∀ y, IsSolution 0 1 (2 / 9) 0 y → y 0 = 2 / 3 → Tendsto y atTop (𝓝 (2 / 3))) ∧
    (∀ y, IsSolution 0 1 (2 / 9) 0 y → y 0 = 5 / 6 → Tendsto y atTop (𝓝 1)) := by
  obtain ⟨hwell, -, -, -, -, -, -, -, hcor, -⟩ :=
    equilibria_and_convergence (s := 0) (γ := 1) (u := 2 / 9) le_rfl zero_le_one (by norm_num)
  obtain ⟨-, -, -, h3⟩ := hcor one_pos
  have hΘ : ThetaTwoB 0 1 (2 / 9) ∨ ThetaThree 0 1 (2 / 9) :=
    Or.inr ⟨by norm_num, by norm_num [criticalRate], by norm_num⟩
  refine ⟨(hwell 0 (by norm_num) (1 / 2) (by norm_num)).1, fun y hy hy0 => ?_,
    fun y hy hy0 => ?_, fun y hy hy0 => ?_⟩
  · have := (h3 hΘ y hy (by rw [hy0]; norm_num)).1 (by rw [hy0, yPlus_example]; norm_num)
    rwa [yMinus_example] at this
  · have := (h3 hΘ y hy (by rw [hy0]; norm_num)).2.1 (by rw [hy0, yPlus_example])
    rwa [yPlus_example] at this
  · exact (h3 hΘ y hy (by rw [hy0]; norm_num)).2.2 (by rw [hy0, yPlus_example]; norm_num)

-- In the genic case `γ = 0`, `s = 1/2`, `u = 1/4`, the equilibria are `1` and `1/2`.
example (y : ℝ) : field (1 / 2) 0 (1 / 4) 0 y = 0 ↔ y = 1 ∨ y = 1 / 2 := by
  obtain ⟨-, -, -, -, -, h, -⟩ :=
    equilibria_and_convergence (s := 1 / 2) (γ := 0) (u := 1 / 4) (by norm_num) le_rfl
      (by norm_num)
  have := (h rfl (by norm_num)).1 y
  rwa [show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num] at this

end DomainsTest.Biology.PopulationGenetics.MutationSelectionInteraction
