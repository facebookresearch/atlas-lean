/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algorithms.AssignmentDual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.NormNum.Eq
import MathlibExt.Combinatorics.Matching.AssignmentDuality

/-! # Tests for integral assignment duality -/

private def completeCost (i j : Fin 2) : ℤ := if i = j then 5 else 1

/-- Compose the integral certificate with Atlas soundness to prove that this complete
2×2 assignment problem attains minimum cost 2. -/
private theorem completeCost_optimal : ∃ σ : Equiv.Perm (Fin 2),
    (∑ i, (completeCost i (σ i) : ℚ)) = 2 ∧
    ∀ τ : Equiv.Perm (Fin 2), (∑ i, (completeCost i (σ i) : ℚ)) ≤
      ∑ i, (completeCost i (τ i) : ℚ) := by
  have hcost (i j : Fin 2) : 0 ≤ completeCost i j := by
    simp only [completeCost]
    split <;> decide
  obtain ⟨u, v, σ, hfeas, htight⟩ :=
    Equiv.Perm.exists_int_assignment_dual (fun _ _ => True) completeCost
      (fun i j _ => hcost i j) ⟨Equiv.refl _, fun _ => trivial⟩
  have hopt := assignment_optimal_of_dual (fun i j => (completeCost i j : ℚ))
    (fun i => (u i : ℚ)) (fun j => (v j : ℚ)) σ
    (fun i j => by exact_mod_cast hfeas i j trivial)
    (fun i => by exact_mod_cast (htight i).2)
  have hswap : (∑ i, (completeCost i (Equiv.swap (0 : Fin 2) 1 i) : ℚ)) = 2 := by
    norm_num [Fin.sum_univ_two, completeCost]
  refine ⟨σ, le_antisymm ((hopt _).trans_eq hswap) ?_, hopt⟩
  calc
    (2 : ℚ) = ∑ _ : Fin 2, (1 : ℚ) := by norm_num [Fin.sum_univ_two]
    _ ≤ ∑ i, (completeCost i (σ i) : ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [completeCost]
      split <;> decide

private def sparseCost (i j : Fin 2) : ℤ := if i = j then 3 else -10

/-- Apply integral assignment duality to obtain tight diagonal potentials when only diagonal
pairs are allowed and the forbidden off-diagonal costs are negative. -/
private theorem sparseCost_tight : ∃ u v : Fin 2 → ℤ, ∀ i, u i + v i = sparseCost i i := by
  obtain ⟨u, v, σ, _, htight⟩ :=
    Equiv.Perm.exists_int_assignment_dual Eq sparseCost
      (fun i j hij => by simp [sparseCost, hij])
      ⟨Equiv.refl _, fun _ => rfl⟩
  refine ⟨u, v, fun i => ?_⟩
  have hi := (htight i).2
  rwa [← (htight i).1] at hi

/-- Necessity of the allowed-permutation hypothesis. A missing row rules out the certificate
conclusion even when all allowed costs are nonnegative. -/
private theorem missingRow_noCertificate : ¬ ∃ (u v : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)),
    (∀ i j, i = 0 → u i + v j ≤ 1) ∧
    (∀ i, i = 0 ∧ u i + v (σ i) = 1) := by
  rintro ⟨_, _, _, _, htight⟩
  exact (by decide : (1 : Fin 2) ≠ 0) (htight 1).1
