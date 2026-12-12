/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ProcessMaterialBalances.OpenElementalBalance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for open elemental balance -/

open Matrix MathlibExt.Chemistry.ProcessMaterialBalances.OpenElementalBalance

-- A nonzero reaction column cancels for every rate, irrespective of the time interval.
example (q : Fin 1 → ℝ) :
    !![(1 : ℝ), 1] *ᵥ (!![-1; 1] *ᵥ q) = 0 := by
  have hbalanced (r : Fin 1) :
      Chemistry.Stoichiometry.IsBalanced (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)
        ((!![-1; 1] : Matrix (Fin 2) (Fin 1) ℝ).col r) := by
    rw [Subsingleton.elim r 0]
    funext b
    rw [Subsingleton.elim b 0]
    norm_num [Chemistry.Stoichiometry.IsBalanced, Matrix.mulVec, Matrix.col, dotProduct,
      Fin.sum_univ_two]
  exact (open_elemental_balance _ _ ∅ convex_empty 0 0 0 0 hbalanced (by simp)).2.1 q

-- Without balance the same row sees a nonzero source.
example : ((!![(1 : ℝ), 1]) *ᵥ ![-1, 2]) 0 = 1 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- On a nonempty interval the element projection drops the reaction term: with the balanced
-- reaction `N = ![-1; 1]`, a nonzero rate `w = ![1]` and inlet `F_in = ![2, 0]`, the species
-- amounts `n t = ![t, t]` move at `![1, 1]`, yet the projected amounts `A *ᵥ n` move at
-- `A *ᵥ (F_in - F_out) = ![2]`, the reaction contribution cancelling.
example (t : ℝ) :
    HasDerivWithinAt
      (fun u : ℝ => (!![(1 : ℝ), 1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ (![u, u] : Fin 2 → ℝ))
      ((!![(1 : ℝ), 1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ ((![2, 0] : Fin 2 → ℝ) - (0 : Fin 2 → ℝ)))
      Set.univ t := by
  have hbalanced (r : Fin 1) :
      Chemistry.Stoichiometry.IsBalanced (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)
        ((!![-1; 1] : Matrix (Fin 2) (Fin 1) ℝ).col r) := by
    rw [Subsingleton.elim r 0]
    funext b
    rw [Subsingleton.elim b 0]
    norm_num [Chemistry.Stoichiometry.IsBalanced, Matrix.mulVec, Matrix.col, dotProduct,
      Fin.sum_univ_two]
  have hspecies : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun u : ℝ => (![u, u] : Fin 2 → ℝ))
        ((fun _ : ℝ => (![2, 0] : Fin 2 → ℝ)) s - (fun _ : ℝ => (0 : Fin 2 → ℝ)) s
          + (!![-1; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ (fun _ : ℝ => (![1] : Fin 1 → ℝ)) s)
        Set.univ s := by
    intro s _
    have hn : HasDerivWithinAt (fun u : ℝ => (![u, u] : Fin 2 → ℝ)) (![1, 1] : Fin 2 → ℝ)
        Set.univ s := by
      rw [hasDerivWithinAt_pi]
      intro i
      fin_cases i <;> simpa [Function.id_def] using hasDerivWithinAt_id s (Set.univ : Set ℝ)
    convert hn using 1
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  exact (open_elemental_balance _ _ Set.univ convex_univ _ _ _ _ hbalanced hspecies).2.2.1 t
    (Set.mem_univ t)
