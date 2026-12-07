/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approach to random-mating equilibrium in an autotetraploid population
-/

@[expose] public section

namespace WantedExt.Biology.AutotetraploidEquilibriumWanted

open Filter
open scoped BigOperators

/-- Random union of gametes with frequencies `x, 2 * y, z` for `AA, Aa, aa`.
The index counts copies of `a`, so the five entries describe
`AAAA, AAAa, AAaa, Aaaa, aaaa`. -/
noncomputable def zygoteFrequencies (x y z : ℝ) (k : Fin 5) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    if i.val + j.val = k.val then ![x, 2 * y, z] i * ![x, 2 * y, z] j else 0

/-- Gametic output of an autotetraploid zygote under random chromosome
segregation (no double reduction): each gamete receives two of the zygote's
four homologous chromosomes, all six pairs being equally likely. Row `k`
(`k = 0, …, 4` copies of `a`, that is `AAAA, AAAa, AAaa, Aaaa, aaaa`) gives the
proportions of the gametes `AA, Aa, aa`: `1, 0, 0`; `1/2, 1/2, 0`;
`1/6, 2/3, 1/6`; `0, 1/2, 1/2`; `0, 0, 1`. These are the tetraploid series of
Haldane's Table I. -/
noncomputable def segregation : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![1 / 6, 2 / 3, 1 / 6],
    ![0, 1 / 2, 1 / 2], ![0, 0, 1]]

/-- Approach to random-mating equilibrium in a large autotetraploid population
with two alleles at one locus. Gamete frequencies are `x n, 2 * y n, z n`;
random union and frequency-proportional pooling use Haldane's segregation table.
The disequilibrium `t n = (y n)^2 - x n * z n` decays by a factor of `1 / 3`
per generation, while both allele frequencies remain constant. The explicit
gamete frequencies converge to `p^2, 2 * p * (1 - p), (1 - p)^2`, where
`p = x 0 + y 0`. This parameterization includes both monomorphic endpoints.
The formulas using the finite allele ratio `u` require positive initial
frequency of allele `a`, namely `0 < y 0 + z 0`.

Source: J. B. S. Haldane, "Theoretical genetics of autopolyploids",
Journal of Genetics 22 (1930), 359–372, Table I on p. 360 and the rate of
approach on p. 365, https://doi.org/10.1007/BF02984197. -/
theorem_wanted autotetraploid_equilibrium (x y z : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 0 ≤ x n ∧ 0 ≤ y n ∧ 0 ≤ z n)
    (h_normalized : ∀ n : ℕ, x n + 2 * y n + z n = 1)
    (h_pool : ∀ (n : ℕ) (j : Fin 3),
      ![x (n + 1), 2 * y (n + 1), z (n + 1)] j =
        ∑ k : Fin 5, zygoteFrequencies (x n) (y n) (z n) k * segregation k j) :
    let t : ℕ → ℝ := fun n => (y n) ^ 2 - x n * z n
    let p : ℝ := x 0 + y 0
    (∀ n : ℕ,
      zygoteFrequencies (x n) (y n) (z n) =
        ![(x n) ^ 2, 4 * x n * y n, 4 * (y n) ^ 2 + 2 * x n * z n,
          4 * y n * z n, (z n) ^ 2] ∧
      x (n + 1) = x n + (2 / 3 : ℝ) * t n ∧
      y (n + 1) = y n - (2 / 3 : ℝ) * t n ∧
      z (n + 1) = z n + (2 / 3 : ℝ) * t n ∧
      t (n + 1) = (1 / 3 : ℝ) * t n ∧
      t n = (1 / 3 : ℝ) ^ n * t 0 ∧
      x n + y n = x 0 + y 0 ∧
      y n + z n = y 0 + z 0 ∧
      t n = y n - p * (1 - p) ∧
      x n = p ^ 2 - (1 / 3 : ℝ) ^ n * t 0 ∧
      y n = p * (1 - p) + (1 / 3 : ℝ) ^ n * t 0 ∧
      z n = (1 - p) ^ 2 - (1 / 3 : ℝ) ^ n * t 0) ∧
    Tendsto x atTop (nhds (p ^ 2)) ∧
    Tendsto y atTop (nhds (p * (1 - p))) ∧
    Tendsto z atTop (nhds ((1 - p) ^ 2)) ∧
    (∀ u : ℝ, 0 < y 0 + z 0 → u = (x 0 + y 0) / (y 0 + z 0) →
      ∀ n : ℕ,
        x n + y n = u / (u + 1) ∧
        y n + z n = 1 / (u + 1) ∧
        t n = y n - u / (u + 1) ^ 2 ∧
        x n = u ^ 2 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 ∧
        y n = u / (u + 1) ^ 2 + (1 / 3 : ℝ) ^ n * t 0 ∧
        z n = 1 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0)

end WantedExt.Biology.AutotetraploidEquilibriumWanted
