/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DiscreteFrechet
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Discrete Fréchet distance tests

Compute small examples directly from the grid-walk definition, and use the distance to bound
an endpoint separation in a metric space.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

example : discreteFrechet (fun _ : Fin 1 => (2 : ℝ)) (fun _ : Fin 1 => 5) = 3 := by
  simp only [discreteFrechet, Finset.sup'_const]
  norm_num [Real.dist_eq]

private def twoPoints (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then 0 else x

-- Visit (0, 0), (0, 1), and (1, 1), in that order.
private def secondFirst (t : Fin 3) : Fin 2 × Fin 2 :=
  (⟨t.val - 1, by have := t.isLt; omega⟩, ⟨min t.val 1, by omega⟩)

-- Even identical sequences can have positive distance: a diagonal step is not legal.
example : discreteFrechet (twoPoints 10) (twoPoints 10) = 10 := by
  simp only [discreteFrechet]
  apply le_antisymm
  · apply (Finset.inf'_le_iff _).2
    refine ⟨secondFirst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · decide
    · apply Finset.sup'_le
      intro t _
      fin_cases t <;> norm_num [secondFirst, twoPoints, Real.dist_eq]
  · apply Finset.le_inf'
    intro w hw
    obtain ⟨hStart, _, hStep⟩ := (Finset.mem_filter.mp hw).2
    have hMiddle : w 1 = (1, 0) ∨ w 1 = (0, 1) := by
      rcases (show _ from hStep 0) with h | h
      · left
        exact Prod.ext (Fin.ext (by simpa [hStart] using h.1)) (by simpa [hStart] using h.2)
      · right
        exact Prod.ext (by simpa [hStart] using h.1) (Fin.ext (by simpa [hStart] using h.2))
    refine Finset.le_sup'_of_le (f := fun t => dist (twoPoints 10 (w t).1) (twoPoints 10 (w t).2))
      (Finset.mem_univ (1 : Fin 3)) ?_
    rcases hMiddle with h | h <;> norm_num [h, twoPoints, Real.dist_eq]

-- Advancing the second index first attains 10; advancing the first index first incurs 20.
example : discreteFrechet (twoPoints 20) (twoPoints 10) = 10 := by
  simp only [discreteFrechet]
  apply le_antisymm
  · apply (Finset.inf'_le_iff _).2
    refine ⟨secondFirst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · decide
    · apply Finset.sup'_le
      intro t _
      fin_cases t <;> norm_num [secondFirst, twoPoints, Real.dist_eq]
  · apply Finset.le_inf'
    intro w hw
    have hEnd : w (2 : Fin 3) = (1, 1) := (Finset.mem_filter.mp hw).2.2.1
    refine Finset.le_sup'_of_le (f := fun t => dist (twoPoints 20 (w t).1) (twoPoints 10 (w t).2))
      (Finset.mem_univ (2 : Fin 3)) ?_
    norm_num [hEnd, twoPoints, Real.dist_eq]

private def threePoints (i : Fin 3) : ℝ := if i = 1 then 7 else 2

-- On a rectangular grid with one stationary walker, the interior can set the leash length.
example : discreteFrechet (fun _ : Fin 1 => (0 : ℝ)) threePoints = 7 := by
  simp only [discreteFrechet]
  apply le_antisymm
  · apply (Finset.inf'_le_iff _).2
    refine ⟨fun t => (0, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · decide
    · apply Finset.sup'_le
      intro t _
      fin_cases t <;> norm_num [threePoints, Real.dist_eq]
  · apply Finset.le_inf'
    intro w hw
    obtain ⟨hStart, _, hStep⟩ := (Finset.mem_filter.mp hw).2
    have hMiddle : (w 1).2 = 1 := by
      rcases (show _ from hStep 0) with h | h
      · have := (w 1).1.isLt
        have hImpossible : (w 1).1.val = 1 := by simpa [hStart] using h.1
        omega
      · exact Fin.ext (by simpa [hStart] using h.2)
    refine Finset.le_sup'_of_le (f := fun t => dist (0 : ℝ) (threePoints (w t).2))
      (Finset.mem_univ (1 : Fin 3)) ?_
    norm_num [hMiddle, threePoints, Real.dist_eq]

-- A client can bound the separation of the starting points by the discrete Fréchet distance.
example {X : Type*} [MetricSpace X] {n m : ℕ} (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) :
    dist (p 0) (q 0) ≤ discreteFrechet p q := by
  simp only [discreteFrechet]
  apply Finset.le_inf'
  intro w hw
  have hStart := (Finset.mem_filter.mp hw).2.1
  simpa only [hStart] using
    Finset.le_sup' (fun t => dist (p (w t).1) (q (w t).2)) (Finset.mem_univ 0)

#print axioms discreteFrechet

end Cslib.Algorithms.Lean.Geometry
