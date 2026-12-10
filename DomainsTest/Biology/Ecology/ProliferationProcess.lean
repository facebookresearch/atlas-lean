/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ProliferationProcess
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum

/-!
# Tests for proliferation processes on graphs

* With `p = 0` and `p = 1` the binomial and Bernoulli processes coincide, and with `p = 0` a single
  mutant never fixes, here on the path `0 - 1 - 2`.
* On the complete graph `K₂`, Bernoulli proliferation with `p = 1` is the Moran process: the
  reproducing mutant turns its single neighbour into a mutant. So the critical parameter of
  `existsUnique_criticalProliferation` on `K₂` is `p_c = 1` for every `r > 0`.
* On the path with three vertices and `r = 2`, there is a critical parameter for each process, and
  fixation from a leaf becomes certain as `r → ∞`.
-/

namespace DomainsTest.Biology.Ecology.ProliferationProcess

open Finset Filter Topology Domains.Biology.Ecology.ProliferationProcess
open Domains.Biology.Ecology.BdDbMoran (fixationProbFrom)
open SimpleGraph (starGraph)

/-! ### The proliferation parameters `0` and `1` -/

example (r : ℝ) : binomialMatrix (starGraph (1 : Fin 3)) r 1 =
    bernoulliMatrix (starGraph (1 : Fin 3)) r 1 :=
  binomialMatrix_one

example (r : ℝ) : binomialMatrix (starGraph (1 : Fin 3)) r 0 =
    bernoulliMatrix (starGraph (1 : Fin 3)) r 0 :=
  binomialMatrix_zero

-- With `p = 0` a mutant at a leaf of the path never fixes.
example : fixationProbFrom (bernoulliMatrix (starGraph (1 : Fin 3)) 2 0) {0} = 0 :=
  fixationProbFrom_bernoulli_zero (SimpleGraph.connected_starGraph 1) two_pos (by decide)

/-! ### The complete graph on two vertices -/

-- Bernoulli proliferation with `p = 1` on `K₂` is the Moran process.
private theorem bernoulliMatrix_one_complete_two (r : ℝ) :
    bernoulliMatrix (⊤ : SimpleGraph (Fin 2)) r 1 =
      Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (⊤ : SimpleGraph (Fin 2))
        (fun _ => r) (fun _ => 1) := by
  have hdeg : ∀ v, (⊤ : SimpleGraph (Fin 2)).degree v ≠ 0 := by decide
  rw [← transitionMatrix_moranKernel hdeg]
  refine transitionMatrix_congr fun v A hA => ?_
  have hN : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).neighborFinset v = {1 - v} := by decide
  rw [hN v, subset_singleton_iff] at hA
  unfold bernoulliKernel moranKernel
  rw [hN v]
  fin_cases v <;> rcases hA with rfl | rfl <;>
    simp [Domains.Biology.Ecology.BirthDeathMoran.dispersal]

-- So the critical parameter on `K₂` is `1`.
example {r : ℝ} (hr : 0 < r) {pc : ℝ} (hpc : pc ∈ Set.Ioc (0 : ℝ) 1)
    (h : meanFixationProb (bernoulliMatrix (⊤ : SimpleGraph (Fin 2)) r pc) =
      Domains.Biology.Ecology.BirthDeathMoran.fixationProb (⊤ : SimpleGraph (Fin 2))
        (fun _ => r) (fun _ => 1)) : pc = 1 := by
  rw [fixationProb_birthDeath_eq, ← bernoulliMatrix_one_complete_two] at h
  by_contra hne
  have hlt : pc < 1 := lt_of_le_of_ne hpc.2 hne
  have hsingle : ∀ v : Fin 2, ({v} : Finset (Fin 2)) ≠ univ := by decide
  have hstrict : meanFixationProb (bernoulliMatrix (⊤ : SimpleGraph (Fin 2)) r pc) <
      meanFixationProb (bernoulliMatrix (⊤ : SimpleGraph (Fin 2)) r 1) := by
    unfold meanFixationProb
    refine div_lt_div_of_pos_right ?_ (by norm_num)
    exact sum_lt_sum_of_nonempty univ_nonempty fun v _ =>
      fixationProbFrom_bernoulli_lt SimpleGraph.connected_top hr (hsingle v) hpc.1.le hlt le_rfl
  linarith

/-! ### The path with three vertices -/

example : ∃! pc : ℝ, pc ∈ Set.Ioc (0 : ℝ) 1 ∧
    meanFixationProb (bernoulliMatrix (starGraph (1 : Fin 3)) 2 pc) =
      Domains.Biology.Ecology.BirthDeathMoran.fixationProb (starGraph (1 : Fin 3))
        (fun _ => 2) (fun _ => 1) ∧
    ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (pc < p → Domains.Biology.Ecology.BirthDeathMoran.fixationProb (starGraph (1 : Fin 3))
        (fun _ => 2) (fun _ => 1) <
          meanFixationProb (bernoulliMatrix (starGraph (1 : Fin 3)) 2 p)) ∧
      (p < pc → meanFixationProb (bernoulliMatrix (starGraph (1 : Fin 3)) 2 p) <
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb (starGraph (1 : Fin 3))
          (fun _ => 2) (fun _ => 1)) :=
  (existsUnique_criticalProliferation (SimpleGraph.connected_starGraph 1) (by simp)
    two_pos).1

example : Tendsto (fun r => fixationProbFrom (bernoulliMatrix (starGraph (1 : Fin 3)) r (1 / 2))
    {0}) atTop (𝓝 1) :=
  ((tendsto_atTop_fixation_absorption (SimpleGraph.connected_starGraph 1)
    (singleton_ne_empty 0) (by decide) (by norm_num) (by norm_num)).2.1).1

end DomainsTest.Biology.Ecology.ProliferationProcess
