/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.TransientCompetitionTolerance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary tests for the graph-order inhibition criterion
-/

open Set TransientCompetition

-- In the counterexample exactly the added endpoint hypothesis fails.
example : ∃ φ ψ : ℝ → ℝ × ℝ, ExhibitsTolerance φ ψ ∧ GraphBoundedBelowOn (Ioi 0) φ ψ ∧
    ¬ GraphBoundedBelowOn (Ici 0) φ ψ := by
  obtain ⟨φ, ψ, hφ, hψ, _, hpos, ht, _⟩ := positiveTimeGraphOrder_counterexample
  refine ⟨φ, ψ, ⟨1, zero_lt_one, ht 1 zero_lt_one⟩, hpos, ?_⟩
  intro hg
  have hy := hg 0 le_rfl 0 le_rfl (by simp [hφ, hψ])
  norm_num [hφ, hψ] at hy

-- With the endpoint graph order in the opposite direction, a genuine inhibition pair is
-- found at time zero. The equal-abscissa condition forces zero, since at all positive times
-- `exp(-2t) < exp(-t)`.
example : ∃ Ω, IsInhibitionRegion (fun p => -p.1 - p.2) Ω ∧
    ((1, 0) : ℝ × ℝ) ∈ Ω ∧ ((1, 1) : ℝ × ℝ) ∈ Ω := by
  let φ (t : ℝ) : ℝ × ℝ := (Real.exp (-t), 0)
  let ψ (t : ℝ) : ℝ × ℝ := (Real.exp (-2 * t), Real.exp (-2 * t))
  let f (p : ℝ × ℝ) := -p.1 - p.2
  have hφ : ∀ t ≥ 0, HasDerivWithinAt (fun s => (φ s).1) (f (φ t)) (Ici 0) t := by
    intro t _
    simpa [φ, f] using (hasDerivAt_id t).neg.exp.hasDerivWithinAt (s := Ici 0)
  have hψ : ∀ t ≥ 0, HasDerivWithinAt (fun s => (ψ s).1) (f (ψ t)) (Ici 0) t := by
    intro t _
    have h : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    convert h.exp.hasDerivWithinAt (s := Ici 0) using 1
    dsimp [ψ, f]
    ring
  have hlt (t : ℝ) (ht : 0 < t) : (ψ t).1 < (φ t).1 := Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨t, ht, heq, Ω, hΩ, hr, hp⟩ := exists_inhibitionRegion_of_tolerance hφ hψ
    (fun _ _ => ⟨(Real.exp_pos _).le, le_rfl⟩)
    (fun _ _ => ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩) (by simp [φ, ψ])
    (fun _ _ _ _ _ => Real.exp_pos _) ⟨1, zero_lt_one, hlt 1 zero_lt_one⟩
  have ht₀ : t = 0 := le_antisymm (le_of_not_gt fun h => (hlt t h).ne heq.symm) ht
  subst t
  exact ⟨Ω, hΩ, by simpa [φ] using hr, by simpa [ψ] using hp⟩
