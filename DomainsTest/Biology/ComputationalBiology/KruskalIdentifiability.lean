/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KruskalIdentifiability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for latent-class parameters

The binary fixture exercises the parameter constraints and its joint distribution.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.KruskalIdentifiability

open WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted

/-- The two rows of the `2 × 2` identity matrix. -/
def identityRows : Fin 2 → Fin 2 → ℝ := fun i u => if u = i then 1 else 0

/-- Two equally weighted latent classes and three binary observed variables, each of which equals
the latent class deterministically. -/
noncomputable def binaryParams : LatentClassParams 2 3 (fun _ => 2) where
  π := fun _ => 1 / 2
  M := fun _ => identityRows
  π_nonneg := by norm_num
  π_sum := by norm_num [Fin.sum_univ_two]
  M_nonneg := by
    intro j i u
    simp only [identityRows]
    split_ifs <;> norm_num
  M_sum := by
    intro j i
    fin_cases i <;> norm_num [identityRows, Fin.sum_univ_two]

/-- The latent-class parameter structure is nonempty for two classes and three binary variables. -/
example : Nonempty (LatentClassParams 2 3 fun _ => 2) := ⟨binaryParams⟩

/-- The all-zero observation has probability one half. -/
example : binaryParams.joint (fun _ => 0) = 1 / 2 := by
  norm_num [LatentClassParams.joint, binaryParams, identityRows, Fin.sum_univ_two,
    Fin.prod_univ_succ]

end DomainsTest.Biology.ComputationalBiology.KruskalIdentifiability
