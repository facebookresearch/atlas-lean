/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.EpistasisScores
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the K2, Gini and G scores of a k-locus genotype model

A case–control table with two genotype combinations, holding `(2, 0)` and `(1, 1)` individuals
in the two phenotype states, has Gini score `1/4`, and its G statistic against the expected
numbers of independence is positive. A pure table has Gini score `0`, any case–control table of
two SNPs has Gini score at most `1/2`, and a single phenotype state gives Gini score `0`. One
genotype combination with counts `(1, 1)` has K2 score `1/6`, both as a BDeu local score and as
the marginal likelihood under a uniform Dirichlet prior.

Source: S. Tuo, J. Zhang, X. Yuan, Y. Zhang and Z. Liu, "FHSA-SED: two-locus model detection
for genome-wide association study with harmony search algorithm", PLoS ONE 11(3) (2016),
e0150669, Methods, Eqs (1), (2), (6) and (7).
-/

namespace DomainsTest.Biology.StatisticalGenetics.EpistasisScores

open Domains.Biology.StatisticalGenetics.EpistasisScores
open WantedExt.Biology.BDeuPurityWanted (bdeuLocalScore)
open MeasureTheory ProbabilityTheory

/-- A case–control table: combination `0` holds `(2, 0)` and combination `1` holds `(1, 1)`. -/
private def table : Fin 2 → Fin 2 → ℕ := ![![2, 0], ![1, 1]]

/-- The expected numbers of `table` under independence: row totals `(2, 2)`, column totals
`(3, 1)` and `4` individuals. -/
private noncomputable def expected : Fin 2 → Fin 2 → ℝ := ![![3 / 2, 1 / 2], ![3 / 2, 1 / 2]]

/-- One genotype combination with one individual in each of two phenotype states. -/
private def k2Table : Fin 1 → Fin 2 → ℕ := ![![1, 1]]

/-- The first combination is pure and the second adds `1/2 · (1 - 1/4 - 1/4)`. -/
example : giniScore table = 1 / 4 := by
  norm_num [giniScore, table, Fin.sum_univ_two]

/-- A pure table has Gini score `0`. -/
example : giniScore (![![2, 0], ![0, 3]] : Fin 2 → Fin 2 → ℕ) = 0 :=
  (giniScore_eq_zero_iff _).2 (by decide)

/-- `table` is not pure, so its Gini score is not `0`. -/
example : giniScore table ≠ 0 := fun h =>
  absurd ((giniScore_eq_zero_iff table).1 h 1 0 1 (by decide) (by decide)) (by decide)

/-- For two SNPs, with nine joint genotypes, and case–control status the Gini score is at most
`1/2`. -/
example (n : (Fin 2 → Fin 3) → Fin 2 → ℕ) : giniScore n ≤ 1 / 2 := by
  have h := (giniScore_mem_Icc n).2
  norm_num at h
  linarith

/-- With a single phenotype state the Gini score is `0`. -/
example (n : Fin 4 → Fin 1 → ℕ) : giniScore n = 0 := by
  have h := giniScore_mem_Icc n
  norm_num at h
  linarith [h.1, h.2]

/-- The G statistic of `table` against its expected numbers under independence is positive. -/
example : 0 < gScore table expected := by
  have hE : ∀ i j, 0 ≤ expected i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [expected]
  have hpos : ∀ i j, table i j ≠ 0 → 0 < expected i j := by
    intro i j _
    fin_cases i <;> fin_cases j <;> norm_num [expected]
  have hsum : ∑ i, ∑ j, expected i j = ∑ i, ∑ j, (table i j : ℝ) := by
    norm_num [expected, table, Fin.sum_univ_two]
  refine lt_of_le_of_ne (gScore_nonneg hE hpos hsum) (Ne.symm fun h => ?_)
  have h00 := (gScore_eq_zero_iff hE hpos hsum).1 h 0 0
  norm_num [expected, table] at h00

/-- A table compared with itself has G statistic `0`. -/
example : gScore table (fun i j => table i j) = 0 := by
  have hsum : ∑ i, ∑ j, (fun i j => (table i j : ℝ)) i j = ∑ i, ∑ j, (table i j : ℝ) := rfl
  exact (gScore_eq_zero_iff (fun i j => Nat.cast_nonneg _)
    (fun i j h => by exact_mod_cast Nat.pos_of_ne_zero h) hsum).2 fun i j => rfl

/-- The K2 score of `k2Table` is `1!/3! · 1! · 1! = 1/6`, as a BDeu local score. -/
example : bdeuLocalScore ((1 * (1 + 1) : ℕ) : ℝ) (fun i => ∑ j, k2Table i j) k2Table = 1 / 6 := by
  rw [← (bdeuLocalScore_eq_prod_factorial k2Table).1]
  norm_num [k2Table, Fin.sum_univ_succ, Fin.prod_univ_succ, Nat.factorial]

/-- The K2 score of `k2Table` is the marginal likelihood `1/6` under a uniform Dirichlet prior. -/
example : ∫⁻ θ, ∏ i, ∏ j, ENNReal.ofReal (θ i j) ^ k2Table i j
    ∂Measure.pi (fun _ : Fin 1 => dirichletMeasure (fun _ : Fin 2 => (1 : ℝ))) =
      ENNReal.ofReal (1 / 6) := by
  rw [lintegral_prod_pow_pi_dirichletMeasure]
  norm_num [k2Table, Fin.sum_univ_succ, Fin.prod_univ_succ, Nat.factorial]

end DomainsTest.Biology.StatisticalGenetics.EpistasisScores
