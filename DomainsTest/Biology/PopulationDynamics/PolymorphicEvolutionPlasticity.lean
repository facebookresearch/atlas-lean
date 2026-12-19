/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.PolymorphicEvolutionPlasticity
import Mathlib.Tactic.NormNum

/-! # Asymmetric switching and branching boundary cases -/

open PhenotypicPlasticity

private noncomputable def model : Rates Unit Bool where
  birth _ := 3
  death _ := 1
  competition p q := if !p && q then 1 else 0
  natural _ p q := if p == q then 0 else if p then 3 else 1
  induced _ p q h := if !p && q && h then 2 else 0
  mutation _ := 0
  mutation_le_one _ := zero_le_one
  kernel x y := if y = x then 1 else 0
  kernel_sum x := by classical simp

private def densities (x : Unit × Bool) : ℝ := if x.2 then 1 else 2

-- The inducing phenotype is counted once; competition is ordered, not symmetrized.
example : ecologicalField model densities ((), false) = -1 ∧
    ecologicalField model densities ((), true) = 5 := by
  constructor <;> norm_num [ecologicalField, switchRate, deathRate, model, densities,
    Fintype.sum_prod_type, Fintype.sum_bool]

-- Even without switching the all-ones zero need not be the least zero: birth 3, death 1.
example : branchingPolynomial (fun _ : Unit => 3) (fun _ => 1) (fun _ _ => 0)
    (fun _ => 1 / 3) () = 0 := by
  norm_num [branchingPolynomial]

-- Self switches, however frequent, cannot alter the singleton class's net growth.
example : invasionFitness (fun _ : Unit => 5) (fun _ => 2) (fun _ _ => 11) = 3 := by
  rw [invasionFitness_singleton]
  norm_num

-- A positive switch to a type with positive survival rules out certain extinction at its source.
example (b d : Bool → ℝ) (y : Bool → ℝ) (hy : ∀ p, y p ≤ 1)
    (hs : branchingPolynomial b d (fun p q => if !p && q then 2 else 0) y false = 0)
    (h : y true < 1) : y false < 1 := by
  apply lt_one_of_switch b d _ y false true hy hs _ _ h
  · intro q
    cases q <;> norm_num
  · norm_num
