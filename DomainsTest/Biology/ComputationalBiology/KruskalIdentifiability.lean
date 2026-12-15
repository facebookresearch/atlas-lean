/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KruskalIdentifiability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for Kruskal's theorem and latent-class parameters

The binary identity rows give a concrete latent-class parameter, attain Kruskal rank two, and
exercise the theorem on a decomposition obtained by swapping and rescaling both rows.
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

/-- The identity rows have exact Kruskal rank two. -/
theorem identityRows_kruskalRank : IsKruskalRank identityRows 2 := by
  refine ⟨le_rfl, ?_, by omega⟩
  intro s hs
  have hs_univ : s = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hs
  subst s
  have hrows : (fun i : (Finset.univ : Finset (Fin 2)) => identityRows i.1) =
      fun i => Pi.single i.1 (1 : ℝ) := by
    funext i u
    simp [identityRows, Pi.single_apply]
  rw [hrows]
  exact (Pi.linearIndependent_single_one (Fin 2) ℝ).comp
    (fun i : (Finset.univ : Finset (Fin 2)) => i.1) Subtype.val_injective

/-- The transposition of the two row indices. -/
def swapRow : Fin 2 → Fin 2 := ![1, 0]

/-- Swap the identity rows and multiply both by `c`. -/
def scaledSwap (c : ℝ) : Fin 2 → Fin 2 → ℝ := fun i u => c * identityRows (swapRow i) u

/-- Kruskal's theorem applies to the identity decomposition after a common row swap and rescalings
`2`, `3`, and `1/6`, whose product is one. -/
example :
    ∃ σ : Equiv.Perm (Fin 2), ∃ c₁ c₂ c₃ : Fin 2 → ℝ,
      (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
        ∀ i, (∀ u, scaledSwap 2 i u = c₁ i * identityRows (σ i) u) ∧
          (∀ v, scaledSwap 3 i v = c₂ i * identityRows (σ i) v) ∧
            ∀ w, scaledSwap (1 / 6) i w = c₃ i * identityRows (σ i) w := by
  apply kruskal_theorem identityRows identityRows identityRows identityRows_kruskalRank
    identityRows_kruskalRank identityRows_kruskalRank (by norm_num) (scaledSwap 2) (scaledSwap 3)
    (scaledSwap (1 / 6))
  intro u v w
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    norm_num [tensorEntry, scaledSwap, swapRow, identityRows, Fin.sum_univ_two]

end DomainsTest.Biology.ComputationalBiology.KruskalIdentifiability
