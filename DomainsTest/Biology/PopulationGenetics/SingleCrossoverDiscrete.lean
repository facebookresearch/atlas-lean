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
* `U_∅ = T_∅` for three sites, the diagonalising coefficient
  `c(∅, {3/2}) = ρ_{1/2} ρ_{5/2} / (ρ_{3/2} + ρ_{1/2} ρ_{5/2})` for four sites, and the two-site
  coefficient functions `a_∅(t) = (1 - ρ)^t`,
  `a_{1/2}(t) = 1 - (1 - ρ)^t` (the source's eq. (17));
* the perfectly linked law on three biallelic sites (mass `1/2` on each of the types
  `(true, true, true)` and `(false, false, false)`), which is not a product: at the type
  `(true, true, true)`, `R_{1/2}` and `R_{3/2}` give `1/4`, `T_∅` gives `1/8`, one step of `Φ`
  with `ρ = (1/4, 1/2)` gives `5/16`, and the recombinators of the subsystem of the sites `0` and
  `2`, which is not a run, give `1/4` (cut at `1/2`) and `1/2` (no cut), all computed from the
  definitions;
* non-vacuity of the hypotheses `ρ_k > 0`, `∑ ρ_k ≤ 1`, and the main theorem applied to the
  perfectly linked law: `T_∅` is an eigenvector with eigenvalue `1/4`, so that
  `T_∅(Φ(p)) = 1/32` at `(true, true, true)`, and the iterates converge exponentially fast to
  linkage equilibrium.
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

-- Three sites: `z(∅, {1/2}) = 0`, so `T_∅` is not coupled to `T_{1/2}`.
theorem linCoeff_empty_zero_three (ρ : Fin 2 → ℝ) : linCoeff ρ ∅ {0} = 0 := by
  have hps : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  rw [linCoeff, linCoeffIn, filter_true_of_mem fun F _ => empty_subset F, hps,
    sum_insert (by decide), sum_singleton, ← blocks, ← blocks, blocks_empty,
    show blocks ({0} : Finset (Fin 2)) = {{0}, {1, 2}} by decide, prod_singleton,
    prod_pair (by decide), show innerCuts (univ : Finset (Fin 3)) \ {0} = {1} by decide,
    show innerCuts ({0} : Finset (Fin 3)) \ {0} = ∅ by decide,
    show innerCuts ({1, 2} : Finset (Fin 3)) \ {0} = {1} by decide]
  simp

-- Three sites: `z(∅, {3/2}) = 0` too.
theorem linCoeff_empty_one_three (ρ : Fin 2 → ℝ) : linCoeff ρ ∅ {1} = 0 := by
  have hps : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
  rw [linCoeff, linCoeffIn, filter_true_of_mem fun F _ => empty_subset F, hps,
    sum_insert (by decide), sum_singleton, ← blocks, ← blocks, blocks_empty,
    show blocks ({1} : Finset (Fin 2)) = {{0, 1}, {2}} by decide, prod_singleton,
    prod_pair (by decide), show innerCuts (univ : Finset (Fin 3)) \ {1} = {0} by decide,
    show innerCuts ({0, 1} : Finset (Fin 3)) \ {1} = {0} by decide,
    show innerCuts ({2} : Finset (Fin 3)) \ {1} = ∅ by decide]
  simp

/-! ### Coefficients of the diagonalisation and of the solution -/

-- Three sites: every `c(∅, H)` with `H ≠ ∅` vanishes, so `U_∅ = T_∅`, for every `ρ` and `p`.
example (ρ : Fin 2 → ℝ) (p : (Fin 3 → Bool) → ℝ) : eigenOperator ρ ∅ p = ldOperator ∅ p := by
  have hU : (univ.filter fun H : Finset (Fin 2) => ∅ ⊆ H) = {∅, {0}, {1}, univ} := by decide
  have h0 : eigenCoeff ρ ∅ {0} = 0 := by
    rw [eigenCoeff_of_ssubset ρ (by decide),
      show (({0} : Finset (Fin 2)).powerset.filter fun K => ∅ ⊆ K ∧ K ≠ {0}) = {∅} by decide,
      sum_singleton, linCoeff_empty_zero_three, mul_zero, zero_div]
  have h1 : eigenCoeff ρ ∅ {1} = 0 := by
    rw [eigenCoeff_of_ssubset ρ (by decide),
      show (({1} : Finset (Fin 2)).powerset.filter fun K => ∅ ⊆ K ∧ K ≠ {1}) = {∅} by decide,
      sum_singleton, linCoeff_empty_one_three, mul_zero, zero_div]
  rw [eigenOperator, hU, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton, eigenCoeff_self, h0, h1, eigenCoeff_univ ρ (by decide)]
  simp

-- Four sites: `c(∅, {3/2}) = ρ_{1/2} ρ_{5/2} / (ρ_{3/2} + ρ_{1/2} ρ_{5/2})`, for every `ρ`.
example (ρ : Fin 3 → ℝ) : eigenCoeff ρ ∅ {1} = ρ 0 * ρ 2 / (ρ 1 + ρ 0 * ρ 2) := by
  have hz : linCoeff ρ ∅ {1} = -(ρ 0 * ρ 2) := by
    have hps : ({1} : Finset (Fin 3)).powerset = {∅, {1}} := by decide
    rw [linCoeff, linCoeffIn, filter_true_of_mem fun F _ => empty_subset F, hps,
      sum_insert (by decide), sum_singleton, ← blocks, ← blocks, blocks_empty,
      show blocks ({1} : Finset (Fin 3)) = {{0, 1}, {2, 3}} by decide, prod_singleton,
      prod_pair (by decide), show innerCuts (univ : Finset (Fin 4)) \ {1} = {0, 2} by decide,
      show innerCuts ({0, 1} : Finset (Fin 4)) \ {1} = {0} by decide,
      show innerCuts ({2, 3} : Finset (Fin 4)) \ {1} = {2} by decide, sum_pair (by decide)]
    simp
    ring
  have h0 : eigenvalue ρ ∅ = 1 - (ρ 0 + ρ 1 + ρ 2) := by
    rw [eigenvalue, blocks_empty, prod_singleton,
      show innerCuts (univ : Finset (Fin 4)) = univ by decide, Fin.sum_univ_three]
  have h1 : eigenvalue ρ {1} = (1 - ρ 0) * (1 - ρ 2) := by
    rw [eigenvalue, show blocks ({1} : Finset (Fin 3)) = {{0, 1}, {2, 3}} by decide,
      prod_pair (by decide), show innerCuts ({0, 1} : Finset (Fin 4)) = {0} by decide,
      show innerCuts ({2, 3} : Finset (Fin 4)) = {2} by decide, sum_singleton, sum_singleton]
  rw [eigenCoeff_of_ssubset ρ (by decide),
    show (({1} : Finset (Fin 3)).powerset.filter fun K => ∅ ⊆ K ∧ K ≠ {1}) = {∅} by decide,
    sum_singleton, eigenCoeff_self, one_mul, hz, h0, h1,
    show 1 - (ρ 0 + ρ 1 + ρ 2) - (1 - ρ 0) * (1 - ρ 2) = -(ρ 1 + ρ 0 * ρ 2) by ring,
    neg_div_neg_eq]

-- Two sites: `λ_∅ = 1 - ρ_{1/2}`.
theorem eigenvalue_empty_two (ρ : Fin 1 → ℝ) : eigenvalue ρ ∅ = 1 - ρ 0 := by
  rw [eigenvalue, blocks_empty, prod_singleton,
    show innerCuts (univ : Finset (Fin 2)) = univ by decide, Fin.sum_univ_one]

-- Two sites: `a_∅(t) = (1 - ρ)^t` (the source's eq. (17)).
example (ρ : Fin 1 → ℝ) (t : ℕ) : solutionCoeff ρ ∅ t = (1 - ρ 0) ^ t := by
  simp [solutionCoeff, eigenCoeff_self, invCoeff_self, eigenvalue_empty_two]

-- Two sites: `a_{1/2}(t) = 1 - (1 - ρ)^t` (the source's eq. (17)).
example (ρ : Fin 1 → ℝ) (t : ℕ) : solutionCoeff ρ univ t = 1 - (1 - ρ 0) ^ t := by
  have hps : (univ : Finset (Fin 1)).powerset = {∅, univ} := by decide
  have hne : (∅ : Finset (Fin 1)) ≠ univ := by decide
  have hu : (univ : Finset (Fin 1)) = {0} := by decide
  have hc : eigenCoeff ρ ∅ {0} = 0 := hu ▸ eigenCoeff_univ ρ hne
  have hc' : invCoeff ρ ∅ {0} = 0 := hu ▸ invCoeff_univ ρ hne
  have hl : eigenvalue ρ {0} = 1 := hu ▸ eigenvalue_univ ρ
  rw [solutionCoeff]
  simp only [hps, powerset_empty, sum_pair hne, sum_singleton]
  simp [eigenCoeff_self, invCoeff_self, hc, hc', hl, eigenvalue_empty_two]
  ring

/-! ### The perfectly linked law on three biallelic sites -/

/-- Indicator of the types `(true, true, true)` and `(false, false, false)`. -/
def linkedCount : (Fin 3 → Bool) → ℕ := fun x => if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

/-- The perfectly linked law on three biallelic sites. -/
noncomputable def linked₃ : (Fin 3 → Bool) → ℝ := fun x => (linkedCount x : ℝ) / 2

theorem linked₃_nonneg : ∀ x, 0 ≤ linked₃ x := fun x => by
  unfold linked₃
  positivity

theorem sum_linked₃ : ∑ x, linked₃ x = 1 := by
  simp only [linked₃, ← sum_div, ← Nat.cast_sum]
  rw [show ∑ x, linkedCount x = 2 by decide]
  norm_num

theorem marginalAt_linked₃ (s : Finset (Fin 3)) (x : Fin 3 → Bool) :
    marginalAt s linked₃ x = ((marginalAt s linkedCount x : ℕ) : ℝ) / 2 := by
  simp only [marginalAt, linked₃, Nat.cast_sum, sum_div]

theorem recombinator_zero_linked₃ : recombinator {0} linked₃ (fun _ => true) = 1 / 4 := by
  rw [recombinator_singleton, marginalAt_linked₃, marginalAt_linked₃,
    show lowerPart (0 : Fin 2) univ = {0} by decide,
    show upperPart (0 : Fin 2) univ = {1, 2} by decide,
    show marginalAt {0} linkedCount (fun _ => true) = 1 by decide,
    show marginalAt {1, 2} linkedCount (fun _ => true) = 1 by decide]
  norm_num

theorem recombinator_one_linked₃ : recombinator {1} linked₃ (fun _ => true) = 1 / 4 := by
  rw [recombinator_singleton, marginalAt_linked₃, marginalAt_linked₃,
    show lowerPart (1 : Fin 2) univ = {0, 1} by decide,
    show upperPart (1 : Fin 2) univ = {2} by decide,
    show marginalAt {0, 1} linkedCount (fun _ => true) = 1 by decide,
    show marginalAt {2} linkedCount (fun _ => true) = 1 by decide]
  norm_num

-- Linkage equilibrium: the product of the three one-site marginals, `(1/2)^3`.
theorem recombinator_univ_linked₃ : recombinator univ linked₃ (fun _ => true) = 1 / 8 := by
  rw [recombinator_univ, Fin.prod_univ_three, marginalAt_linked₃, marginalAt_linked₃,
    marginalAt_linked₃, show marginalAt {0} linkedCount (fun _ => true) = 1 by decide,
    show marginalAt {1} linkedCount (fun _ => true) = 1 by decide,
    show marginalAt {2} linkedCount (fun _ => true) = 1 by decide]
  norm_num

-- A subsystem that is not a run: the sites `0` and `2`, cut at link `1/2`, form the blocks `{0}`
-- and `{2}`; with no cut they form one block.
example : subRecombinator {0, 2} {0} linked₃ (fun _ => true) = 1 / 4 := by
  rw [subRecombinator, show blocksIn ({0, 2} : Finset (Fin 3)) {0} = {{0}, {2}} by decide,
    prod_pair (by decide), marginalAt_linked₃, marginalAt_linked₃,
    show marginalAt {0} linkedCount (fun _ => true) = 1 by decide,
    show marginalAt {2} linkedCount (fun _ => true) = 1 by decide]
  norm_num

example : subRecombinator {0, 2} ∅ linked₃ (fun _ => true) = 1 / 2 := by
  rw [subRecombinator, show blocksIn ({0, 2} : Finset (Fin 3)) ∅ = {{0, 2}} by decide,
    prod_singleton, marginalAt_linked₃,
    show marginalAt {0, 2} linkedCount (fun _ => true) = 1 by decide]
  norm_num

-- `T_∅ = R_∅ - R_{1/2} - R_{3/2} + R_{1/2, 3/2}` at `(true, true, true)`.
theorem ldOperator_empty_linked₃ : ldOperator ∅ linked₃ (fun _ => true) = 1 / 8 := by
  have hU : (univ.filter fun H : Finset (Fin 2) => ∅ ⊆ H) = {∅, {0}, {1}, univ} := by decide
  rw [ldOperator, hU, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sdiff_empty, recombinator_empty,
    recombinator_zero_linked₃, recombinator_one_linked₃, recombinator_univ_linked₃]
  norm_num [linked₃, linkedCount]

-- One step of `Φ` at `(true, true, true)` with `ρ = (1/4, 1/2)`:
-- `1/2 + ρ_0 (1/4 - 1/2) + ρ_1 (1/4 - 1/2) = 5/16`.
example : recombinationStep ρ₃ linked₃ (fun _ => true) = 5 / 16 := by
  simp only [recombinationStep, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.sum_univ_two,
    smul_eq_mul]
  rw [recombinator_zero_linked₃, recombinator_one_linked₃]
  norm_num [ρ₃, linked₃, linkedCount]

/-! ### The main theorem applied to the perfectly linked law -/

-- For three sites the single segment of `∅` has two links, so `T_∅` is an eigenvector, with
-- eigenvalue `λ_∅ = 1 - ρ_0 - ρ_1 = 1/4`: `T_∅(Φ(p)) = 1/4 · 1/8` at `(true, true, true)`.
example : ldOperator ∅ (recombinationStep ρ₃ linked₃) (fun _ => true) = 1 / 32 := by
  obtain ⟨h, -⟩ := haldane_linearisation_diagonalisation (fun _ : Fin 3 => Bool) ρ₃ ρ₃_pos
    sum_ρ₃_le
  have he := (h linked₃ linked₃_nonneg sum_linked₃).2.2.2.2.2.2.2.2.1 ∅ fun B hB => by
    rw [blocks_empty, mem_singleton] at hB
    subst hB
    decide
  rw [he, Pi.smul_apply, smul_eq_mul, ldOperator_empty_linked₃, eigenvalue, blocks_empty,
    prod_singleton, show innerCuts (univ : Finset (Fin 3)) = univ by decide]
  norm_num [ρ₃, Fin.sum_univ_two]

-- The iterates converge exponentially fast to linkage equilibrium.
example : ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ t : ℕ,
    ∑ x, |(recombinationStep ρ₃)^[t] linked₃ x - recombinator univ linked₃ x| ≤ C * r ^ t :=
  ((haldane_linearisation_diagonalisation (fun _ : Fin 3 => Bool) ρ₃ ρ₃_pos sum_ρ₃_le).1
    linked₃ linked₃_nonneg sum_linked₃).2.2.2.2.2.2.2.2.2.2

end DomainsTest.Biology.PopulationGenetics.SingleCrossoverDiscrete
