/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.MixedLagrangeDuality

open MathlibExt.Analysis.Convex.LagrangeDuality

-- In the problem `min x` subject to `x = 2`, the free multiplier `-1` attains the
-- optimum. Test the supremum itself: its upper bound uses the feasible point `x = 2`.
example : mixedDualValue Set.univ id (fun i : Fin 0 ↦ Fin.elim0 i)
    (fun x (_ : Fin 1) ↦ x - 2) = (2 : EReal) := by
  let f : Fin 0 → ℝ → ℝ := fun i ↦ Fin.elim0 i
  let a : ℝ → Fin 1 → ℝ := fun x _ ↦ x - 2
  have certificate : mixedDualFunction Set.univ id f a 0 (fun _ ↦ -1) = (2 : EReal) := by
    norm_num [f, a, mixedDualFunction, dualFunction, lagrangian]
    rfl
  change mixedDualValue Set.univ id f a = 2
  apply le_antisymm
  · refine (mixedDualValue_le_primalValue Set.univ id f a).trans ?_
    have hx : (2 : ℝ) ∈ {x | x ∈ {y ∈ (Set.univ : Set ℝ) | a y = 0} ∧ ∀ i, f i x ≤ 0} := by
      refine ⟨⟨Set.mem_univ _, ?_⟩, fun i ↦ Fin.elim0 i⟩
      funext j
      norm_num [a]
    calc
      _ ≤ ((id (2 : ℝ) : ℝ) : EReal) := iInf₂_le (2 : ℝ) hx
      _ = _ := rfl
  · calc
      (2 : EReal) = mixedDualFunction Set.univ id f a 0 (fun _ ↦ -1) := certificate.symm
      _ ≤ mixedDualValue Set.univ id f a :=
        le_iSup_of_le (0 : Fin 0 → ℝ) (le_iSup_of_le le_rfl
          (le_iSup (fun ν ↦ mixedDualFunction Set.univ id f a 0 ν) (fun _ ↦ -1)))

-- No equality equations recovers the original inequality-only dual function.
example {E ι : Type*} [Fintype ι] (D : Set E) (f₀ : E → ℝ) (f : ι → E → ℝ) (μ : ι → ℝ) :
    mixedDualFunction D f₀ f (fun _ (_ : Fin 0) ↦ 0) μ 0 = dualFunction D f₀ f μ := by
  simp [mixedDualFunction]
