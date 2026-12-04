/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.HaploidTwoLocusSelection

/-! # Tests for haploid two-locus selection in linkage equilibrium

Two alleles at each locus, with haplotype fitnesses `B = [[11/10, 9/10], [9/10, 13/10]]`, all in
`[1 - s, 1 + s]` for `s = 3/10 < 1` (weak selection), with distinct entries in each row and each
column. -/

namespace DomainsTest.Biology.PopulationGenetics.HaploidTwoLocusSelection

open Convexity Domains.Biology.PopulationGenetics.HaploidTwoLocusSelection
open MathlibExt.GameTheory.CoordinationReplicator
open MathlibExt.Biology.PopulationGenetics.Classical.MultiallelicLD (alleleFreqFst alleleFreqSnd)
open MathlibExt.Biology.Dynamics.AsymmetricESS (prodStrategy)
open scoped Matrix

private noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := !![11 / 10, 9 / 10; 9 / 10, 13 / 10]

-- The weak-selection hypothesis of the model is satisfiable, with `s = 3/10`.
example : ∀ i j, B i j ∈ Set.Icc (1 - 3 / 10 : ℝ) (1 + 3 / 10) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B]

-- Weak selection with `s < 1` makes every fitness positive.
example {M N : Type*} (B : Matrix M N ℝ) {s : ℝ} (hs : s < 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (1 - s) (1 + s)) : ∀ i j, 0 < B i j :=
  fun i j => by linarith [(hB i j).1]

-- Distinct entries in each row and each column hold for the example.
example : (∀ i j j', j ≠ j' → B i j ≠ B i j') ∧ ∀ j i i', i ≠ i' → B i j ≠ B i' j := by
  refine ⟨fun i j j' => ?_, fun j i i' => ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases j' <;> norm_num [B]
  · fin_cases j <;> fin_cases i <;> fin_cases i' <;> norm_num [B]

private noncomputable def uniform : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

-- Linkage equilibrium of uniform allele frequencies: each haplotype has frequency `1/4`.
example (g : Fin 2 × Fin 2) : prodStrategy (profileVec (uniform, uniform)).1
    (profileVec (uniform, uniform)).2 g = 1 / 4 := by
  fin_cases g <;> norm_num [prodStrategy, uniform, profileVec]

-- Selection on the uniform haplotypes: frequencies `B i j / ∑ B = B i j / (21/5)`.
example : selectHaplotypes B (prodStrategy (profileVec (uniform, uniform)).1
    (profileVec (uniform, uniform)).2) (1, 1) = 13 / 42 := by
  norm_num [selectHaplotypes, MathlibExt.Biology.PopulationGenetics.Selection.select,
    MathlibExt.Biology.PopulationGenetics.Selection.meanFitness, prodStrategy, uniform,
    profileVec, Fintype.sum_prod_type, Fin.sum_univ_two, B]

-- The allele frequencies after one generation, computed through the haplotypes, agree with the
-- discrete replicator step `(10/21, 11/21)` at each locus.
example : alleleUpdate B (profileVec (uniform, uniform)) =
    (![10 / 21, 11 / 21], ![10 / 21, 11 / 21]) := by
  rw [alleleUpdate_eq_replicatorMap]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      norm_num [replicatorMap, payoff, uniform, profileVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, B]
  · fin_cases j <;>
      norm_num [replicatorMap, payoff, uniform, profileVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, B]

example : alleleUpdate B (profileVec (uniform, uniform)) =
    (alleleFreqFst (selectHaplotypes B (prodStrategy (profileVec (uniform, uniform)).1
        (profileVec (uniform, uniform)).2)),
      alleleFreqSnd (selectHaplotypes B (prodStrategy (profileVec (uniform, uniform)).1
        (profileVec (uniform, uniform)).2))) :=
  rfl

-- The allele frequencies of linkage-equilibrium haplotype frequencies are the allele frequencies
-- they are built from, at each locus.
example (w : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 3)) :
    alleleFreqFst (prodStrategy (profileVec w).1 (profileVec w).2) = (profileVec w).1 ∧
      alleleFreqSnd (prodStrategy (profileVec w).1 (profileVec w).2) = (profileVec w).2 :=
  ⟨alleleFreqFst_prodStrategy w, alleleFreqSnd_prodStrategy w⟩

-- The mean fitness of linkage-equilibrium frequencies is the payoff `xᵀ B y`.
example : MathlibExt.Biology.PopulationGenetics.Selection.meanFitness
    (prodStrategy (profileVec (uniform, uniform)).1 (profileVec (uniform, uniform)).2)
      (fun g => B g.1 g.2) = 21 / 20 := by
  rw [meanFitness_prodStrategy]
  norm_num [payoff, uniform, profileVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]

-- Fixation of allele `0` at both loci is a fixed point of the allele-frequency update.
example : Function.IsFixedPt (alleleUpdate B)
    (profileVec (StdSimplex.single (0 : Fin 2), StdSimplex.single (0 : Fin 2))) := by
  rw [alleleUpdate_eq_replicatorMap]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      simp [replicatorMap, payoff, profileVec, Matrix.mulVec, dotProduct, B, Finsupp.single_apply]
  · fin_cases j <;>
      simp [replicatorMap, payoff, profileVec, Matrix.mulVec, Matrix.vecMul, dotProduct, B,
        Finsupp.single_apply]

end DomainsTest.Biology.PopulationGenetics.HaploidTwoLocusSelection
