/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.IntrogressionBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the introgression of a multilocus deleterious block

A single locus has equilibrium frequency `m / s`; without recombination only whole blocks remain;
for two loci with `s = c = m = 1` the equilibrium is `P*(1) = 2/3`, `P*(2) = 1/3`, it is the only
equilibrium, and its mean deleterious-allele frequency `2/3` matches the `θ = 1` formula.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.PopulationGenetics.IntrogressionBlock

open Finset Domains.Biology.PopulationGenetics.IntrogressionBlock

/-- A single locus: the equilibrium frequency is `m / s`. -/
example (s c m : ℝ) : blockEquilibrium 1 s c m 1 = m / s := by
  simp [blockEquilibrium]

/-- Without recombination, shorter fragments are absent at equilibrium. -/
example (L : ℕ) (s m : ℝ) (y : ℕ) (hy : y < L) : blockEquilibrium L s 0 m y = 0 := by
  simp [blockEquilibrium, hy.ne]

/-- Two loci, `s = c = m = 1`: the explicit equilibrium. -/
theorem blockEquilibrium_two_two : blockEquilibrium 2 1 1 1 2 = 1 / 3 := by
  norm_num [blockEquilibrium]

theorem blockEquilibrium_two_one : blockEquilibrium 2 1 1 1 1 = 2 / 3 := by
  rw [blockEquilibrium, ite_eq_right (by norm_num)]
  rw [show Ioo 1 2 = (∅ : Finset ℕ) by rfl, show Icc 1 2 = ({1, 2} : Finset ℕ) by rfl]
  norm_num

/-- These values satisfy the page's equilibrium equations directly. -/
example : -((1 : ℝ) * 2 + 1 * (2 - 1)) * (1 / 3) + 1 = 0 ∧
    -((1 : ℝ) * 1 + 1 * (1 - 1)) * (2 / 3) + 2 * 1 * (1 / 3) = 0 := by
  norm_num

/-- The frequencies `(2/3, 1/3)` are an equilibrium, and the only one. -/
example (P : ℕ → ℝ) : IsBlockEquilibrium 2 1 1 1 P ↔ P 1 = 2 / 3 ∧ P 2 = 1 / 3 := by
  rw [isBlockEquilibrium_iff_eq one_pos zero_le_one]
  constructor
  · intro h
    exact ⟨(h 1 (by decide)).trans blockEquilibrium_two_one,
      (h 2 (by decide)).trans blockEquilibrium_two_two⟩
  · rintro ⟨h1, h2⟩ y hy
    have : y = 1 ∨ y = 2 := by have := mem_Icc.mp hy; omega
    rcases this with rfl | rfl
    · rw [h1, blockEquilibrium_two_one]
    · rw [h2, blockEquilibrium_two_two]

/-- The constant family at the equilibrium solves the block-frequency equation. -/
example : IsBlockSolution 2 1 1 1 (fun _ => blockEquilibrium 2 1 1 1) :=
  (isBlockEquilibrium_iff one_pos zero_le_one (by norm_num)).1.mpr
    ((isBlockEquilibrium_iff_eq one_pos zero_le_one).mpr fun _ _ => rfl)

/-- The mean deleterious-allele frequency for two loci at `θ = 1`, directly. -/
example : meanFrequency 2 (blockEquilibrium 2 1 1 1) = 2 / 3 := by
  rw [meanFrequency, show Icc 1 2 = ({1, 2} : Finset ℕ) by rfl, sum_pair (by norm_num),
    blockEquilibrium_two_one, blockEquilibrium_two_two]
  norm_num

/-- The same value from the `θ = 1` formula `(m / (s L)) ∑_{y=1}^{L} 1 / (2 y - 1)`. -/
example : meanFrequency 2 (blockEquilibrium 2 1 1 1) = 2 / 3 := by
  obtain ⟨ε, -, h⟩ := meanFrequency_blockEquilibrium_self
  rw [(h 2 (by norm_num) 1 one_pos 1).1, show Icc 1 2 = ({1, 2} : Finset ℕ) by rfl,
    sum_pair (by norm_num)]
  norm_num

/-- Equal ratios `m / s` and `θ = s / c` give equal equilibria. -/
example (y : ℕ) (hy : y ∈ Icc 1 3) : blockEquilibrium 3 2 4 6 y = blockEquilibrium 3 1 2 3 y :=
  (blockEquilibrium_eq (by norm_num) (by norm_num) 3).2.2 2 4 6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) y hy

/-- Sex-averaged parameters, and `θ_X = (3/2) θ_A = 3/2` for `s = c = 1`. -/
example : autosomalParameter 1 3 = 2 ∧ xLinkedParameter 1 4 = 2 ∧
    xLinkedParameter 1 1 / xLinkedParameter 1 0 = 3 / 2 := by
  norm_num [autosomalParameter, xLinkedParameter]

example : xLinkedParameter 1 1 / xLinkedParameter 1 0 =
    3 / 2 * (autosomalParameter 1 1 / autosomalParameter 1 1) :=
  (xLinkedCoupling_eq 1 one_ne_zero).1

end DomainsTest.Biology.PopulationGenetics.IntrogressionBlock
