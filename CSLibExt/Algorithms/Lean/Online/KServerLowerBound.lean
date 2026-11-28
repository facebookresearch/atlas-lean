/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.Online.KServer
import Mathlib.Tactic

@[expose] public section

/-!
Deterministic k-server lower bound on the uniform metric by reduction to paging
(Borodin–El-Yaniv, ch. 10). This file has the uniform metric and the per-miss
move bound so far.
-/

namespace Cslib.Algorithms.Lean.Online.KServer

open CompetitiveFramework

variable {k : ℕ}

/-- The uniform metric on `Fin m`: every two distinct points are at distance 1. -/
def uniform (m : ℕ) : RatMetric (Fin m) where
  d x y := if x = y then 0 else 1
  d_self x := by simp
  d_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  d_triangle x y z := by
    by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all
  eq_of_d_eq_zero := by
    intro x y h
    by_contra hne
    simp [hne] at h

theorem uniform_d (m : ℕ) (x y : Fin m) :
    (uniform m).d x y = if x = y then (0 : ℚ) else 1 := rfl

/-- On the uniform metric, moving from a configuration not covering `r`
to one covering `r` costs at least 1. -/
theorem matchDist_ge_one_of_not_cover (A B : Fin k → Fin (k + 1)) (r : Fin (k + 1))
    (hA : ∀ i, A i ≠ r) (hB : ∃ i, B i = r) :
    1 ≤ RatMetric.matchDist (uniform (k + 1)) A B := by
  unfold RatMetric.matchDist
  apply Finset.le_inf'
  intro π _
  obtain ⟨j, hj⟩ := hB
  have hBj : B (π (π.symm j)) = r := by rw [Equiv.apply_symm_apply π j, hj]
  have h1 : (uniform (k + 1)).d (A (π.symm j)) (B (π (π.symm j))) = 1 := by
    rw [hBj, uniform_d]
    simp [hA (π.symm j)]
  calc (1 : ℚ) = (uniform (k + 1)).d (A (π.symm j)) (B (π (π.symm j))) := h1.symm
    _ ≤ ∑ i, (uniform (k + 1)).d (A i) (B (π i)) :=
        Finset.single_le_sum (fun i _ => (uniform (k + 1)).d_nonneg _ _) (Finset.mem_univ _)

end Cslib.Algorithms.Lean.Online.KServer
