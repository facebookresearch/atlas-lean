/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SingleCrossoverDiscrete
import Mathlib.Tactic

/-! Tests for discrete-time single-crossover recombination:

* the blocks and segments cut out by a set of links, including the ten-site example of the
  source's Figure 1 (`G = {5/2, 13/2, 15/2}`, links `2, 6, 7` here);
* the eigenvalues `λ_G` for three sites with `ρ = (1/4, 1/2)`, computed from the definition;
* the coefficients of the linearisation against the source's examples: for four sites
  `T_∅(Φ(p)) = (1 - ρ_{1/2} - ρ_{3/2} - ρ_{5/2}) T_∅(p) - ρ_{1/2} ρ_{5/2} T_{3/2}(p)` (Section 4),
  that is `z(∅, {1}) = -ρ_0 ρ_2`, and `z(∅, {0}) = 0` for three sites;
* non-vacuity of the hypotheses `ρ_k > 0`, `∑ ρ_k ≤ 1`, and the main theorem applied to three
  biallelic sites: `T_∅` is an eigenvector with eigenvalue `1/4`, and the iterates converge
  exponentially fast to linkage equilibrium.
-/

open Finset

namespace DomainsTest.Biology.PopulationGenetics.SingleCrossoverDiscrete

open Domains.Biology.PopulationGenetics.SingleCrossoverDiscrete
open MathlibExt.Combinatorics.IntervalCuts
open MathlibExt.Probability.FiniteProductMarginal

/-! ### Blocks and segments -/

example : blocks (∅ : Finset (Fin 2)) = {univ} := by decide

example : blocks ({0} : Finset (Fin 2)) = {{0}, {1, 2}} := by decide

example : blocks (univ : Finset (Fin 2)) = {{0}, {1}, {2}} := by decide

-- The source's Figure 1: sites `0, …, 9`, cut at the links `5/2, 13/2, 15/2` (`2, 6, 7`), give
-- the runs `{0, 1, 2}, {3, 4, 5, 6}, {7}, {8, 9}` and the segments
-- `{1/2, 3/2}, {7/2, 9/2, 11/2}, ∅, {17/2}`.
example : blocks ({2, 6, 7} : Finset (Fin 9)) = {{0, 1, 2}, {3, 4, 5, 6}, {7}, {8, 9}} := by
  decide

example : (blocks ({2, 6, 7} : Finset (Fin 9))).image innerCuts = {{0, 1}, {3, 4, 5}, ∅, {8}} := by
  decide

/-! ### Eigenvalues for three sites -/

/-- Crossover probabilities `ρ = (1/4, 1/2)` at the two links of three sites. -/
noncomputable def ρ₃ : Fin 2 → ℝ := ![1 / 4, 1 / 2]

theorem ρ₃_pos : ∀ k, 0 < ρ₃ k := by
  intro k
  fin_cases k <;> norm_num [ρ₃]

theorem sum_ρ₃_le : ∑ k, ρ₃ k ≤ 1 := by
  norm_num [ρ₃, Fin.sum_univ_two]

-- `λ_∅ = 1 - ρ_0 - ρ_1`
example : eigenvalue ρ₃ ∅ = 1 / 4 := by
  rw [eigenvalue, blocks_empty, prod_singleton,
    show innerCuts (univ : Finset (Fin 3)) = univ by decide]
  norm_num [ρ₃, Fin.sum_univ_two]

-- `λ_{0} = 1 - ρ_1`
example : eigenvalue ρ₃ {0} = 1 / 2 := by
  rw [eigenvalue, show blocks ({0} : Finset (Fin 2)) = {{0}, {1, 2}} by decide,
    prod_pair (by decide), show innerCuts ({0} : Finset (Fin 3)) = ∅ by decide,
    show innerCuts ({1, 2} : Finset (Fin 3)) = {1} by decide]
  norm_num [ρ₃]

-- `λ_{1} = 1 - ρ_0`
example : eigenvalue ρ₃ {1} = 3 / 4 := by
  rw [eigenvalue, show blocks ({1} : Finset (Fin 2)) = {{0, 1}, {2}} by decide,
    prod_pair (by decide), show innerCuts ({0, 1} : Finset (Fin 3)) = {0} by decide,
    show innerCuts ({2} : Finset (Fin 3)) = ∅ by decide]
  norm_num [ρ₃]

example : eigenvalue ρ₃ univ = 1 := eigenvalue_univ ρ₃

-- One single-crossover event avoids link `0` with probability `1 - ρ_0 = 3/4`.
example : ∑ o, (if Avoids {0} o then crossoverLaw ρ₃ o else 0) = 3 / 4 := by
  rw [sum_crossoverLaw_avoids, sum_singleton]
  norm_num [ρ₃]

example : eigenvalue ρ₃ ∅ < eigenvalue ρ₃ {0} :=
  eigenvalue_lt_eigenvalue ρ₃_pos sum_ρ₃_le (by decide)

/-! ### Coefficients of the linearisation against the source's examples -/

-- Four sites (links `0, 1, 2`, the source's `1/2, 3/2, 5/2`): `z(∅, {1}) = -ρ_0 ρ_2`, for every
-- `ρ` (the source's display for `T_∅(Φ(p))` in Section 4).
example (ρ : Fin 3 → ℝ) : linCoeff ρ ∅ {1} = -(ρ 0 * ρ 2) := by
  have hps : ({1} : Finset (Fin 3)).powerset = {∅, {1}} := by decide
  rw [linCoeff, linCoeffIn, filter_true_of_mem fun F _ => empty_subset F, hps,
    sum_insert (by decide), sum_singleton, ← blocks, ← blocks, blocks_empty,
    show blocks ({1} : Finset (Fin 3)) = {{0, 1}, {2, 3}} by decide, prod_singleton,
    prod_pair (by decide), show innerCuts (univ : Finset (Fin 4)) \ {1} = {0, 2} by decide,
    show innerCuts ({0, 1} : Finset (Fin 4)) \ {1} = {0} by decide,
    show innerCuts ({2, 3} : Finset (Fin 4)) \ {1} = {2} by decide, sum_pair (by decide)]
  simp
  ring

-- Four sites: `z(∅, ∅) = 1 - ρ_0 - ρ_1 - ρ_2`.
example (ρ : Fin 3 → ℝ) : linCoeff ρ ∅ ∅ = 1 - (ρ 0 + ρ 1 + ρ 2) := by
  rw [linCoeff_empty_empty, Fin.sum_univ_three]

-- Three sites: `z(∅, {0}) = 0`, so `T_∅` is not coupled to `T_{1/2}`.
example (ρ : Fin 2 → ℝ) : linCoeff ρ ∅ {0} = 0 := by
  have hps : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  rw [linCoeff, linCoeffIn, filter_true_of_mem fun F _ => empty_subset F, hps,
    sum_insert (by decide), sum_singleton, ← blocks, ← blocks, blocks_empty,
    show blocks ({0} : Finset (Fin 2)) = {{0}, {1, 2}} by decide, prod_singleton,
    prod_pair (by decide), show innerCuts (univ : Finset (Fin 3)) \ {0} = {1} by decide,
    show innerCuts ({0} : Finset (Fin 3)) \ {0} = ∅ by decide,
    show innerCuts ({1, 2} : Finset (Fin 3)) \ {0} = {1} by decide]
  simp

/-! ### The main theorem applied to three biallelic sites -/

/-- The uniform population on three biallelic sites. -/
noncomputable def uniform₃ : (Fin 3 → Bool) → ℝ := fun _ => 1 / 8

theorem uniform₃_nonneg : ∀ x, 0 ≤ uniform₃ x := fun _ => by norm_num [uniform₃]

theorem sum_uniform₃ : ∑ x, uniform₃ x = 1 := by
  simp [uniform₃]

-- For three sites the single segment of `∅` has two links, so `T_∅` is an eigenvector, with
-- eigenvalue `λ_∅ = 1 - ρ_0 - ρ_1 = 1/4`.
example : ldOperator ∅ (recombinationStep ρ₃ uniform₃) =
    eigenvalue ρ₃ ∅ • ldOperator ∅ uniform₃ := by
  obtain ⟨h, -⟩ := haldane_linearisation_diagonalisation (fun _ : Fin 3 => Bool) ρ₃ ρ₃_pos
    sum_ρ₃_le
  refine (h uniform₃ uniform₃_nonneg sum_uniform₃).2.2.2.2.2.2.2.2.1 ∅ fun B hB => ?_
  rw [blocks_empty, mem_singleton] at hB
  subst hB
  decide

-- The iterates converge exponentially fast to linkage equilibrium.
example : ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ t : ℕ,
    ∑ x, |(recombinationStep ρ₃)^[t] uniform₃ x - recombinator univ uniform₃ x| ≤ C * r ^ t :=
  ((haldane_linearisation_diagonalisation (fun _ : Fin 3 => Bool) ρ₃ ρ₃_pos sum_ρ₃_le).1
    uniform₃ uniform₃_nonneg sum_uniform₃).2.2.2.2.2.2.2.2.2.2

end DomainsTest.Biology.PopulationGenetics.SingleCrossoverDiscrete
