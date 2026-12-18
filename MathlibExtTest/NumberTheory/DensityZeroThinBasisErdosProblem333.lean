/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333

/-!
# Tests for thin bases for sets of density zero

An existential consequence of
`MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted.densityZeroHasThinBasis_refuted`
retains both natural density zero and the obstruction to every thin covering basis. Concrete
examples check two-fold addition with a zero summand and counting on a positive interval.
-/

namespace MathlibExtTest.NumberTheory.DensityZeroThinBasisErdosProblem333

open Filter Topology Asymptotics
open scoped Pointwise
open MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted

example : ∃ A : Set ℕ,
    Tendsto (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∀ B : Set ℕ,
        (fun N : ℕ => ((B ∩ Set.Icc 1 N).ncard : ℝ)) =o[atTop]
          (fun N : ℕ => Real.sqrt N) → ∃ a ∈ A, a ∉ B + B := by
  classical
  have h := densityZeroHasThinBasis_refuted
  unfold densityZeroHasThinBasis at h
  obtain ⟨A, hA⟩ := not_forall.mp h
  obtain ⟨hdensity, hno⟩ := not_imp.mp hA
  refine ⟨A, hdensity, ?_⟩
  intro B hthin
  have hsubset : ¬ A ⊆ B + B := fun hcover => hno ⟨B, hcover, hthin⟩
  obtain ⟨a, ha⟩ := not_forall.mp hsubset
  exact ⟨a, (not_imp.mp ha).1, (not_imp.mp ha).2⟩

example : ({1, 4, 7} : Set ℕ) ⊆ ({0, 1, 3, 4} : Set ℕ) + {0, 1, 3, 4} := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact Set.mem_add.mpr ⟨0, by simp, 1, by simp, rfl⟩
  · exact Set.mem_add.mpr ⟨0, by simp, 4, by simp, rfl⟩
  · exact Set.mem_add.mpr ⟨3, by simp, 4, by simp, rfl⟩

example : (({0, 1, 3, 4} : Set ℕ) ∩ Set.Icc 1 7).ncard = 3 := by
  have h : ({0, 1, 3, 4} : Set ℕ) ∩ Set.Icc 1 7 = {1, 3, 4} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    omega
  rw [h]
  simp

end MathlibExtTest.NumberTheory.DensityZeroThinBasisErdosProblem333
