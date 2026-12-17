/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PoinsotOrbits
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Critical orbit checks for moments `(1, 3/2, 3)`

The two signs of the last component give opposite axial velocities at time zero.
Both solutions join the two poles and neither ever passes through a pole.
-/

open Mechanics.Poinsot Filter Topology Set

namespace PhyslibExtTest.Mechanics.PoinsotOrbits

private noncomputable def inertia : Fin 3 → ℝ := ![1, 3 / 2, 3]

example (x : ℝ) (hx : x = 2 ∨ x = -2) :
    ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = ![2, 1, x] ∧ IsIntegralCurve γ (fun _ => momentumField inertia) ∧
      HasDerivAt (fun t => γ t 1) (4 * x / 3) 0 ∧
      (∀ t, γ t ≠ ![0, 3, 0] ∧ γ t ≠ ![0, -3, 0]) ∧
      ((Tendsto γ atBot (𝓝 ![0, 3, 0]) ∧ Tendsto γ atTop (𝓝 ![0, -3, 0])) ∨
       (Tendsto γ atBot (𝓝 ![0, -3, 0]) ∧ Tendsto γ atTop (𝓝 ![0, 3, 0]))) := by
  have mem : ![2, 1, x] ∈ momentumPolhode inertia 3 (3 ^ 2 / (2 * (3 / 2))) \
      {![0, 3, 0], ![0, -3, 0]} := by
    rcases hx with rfl | rfl <;>
      norm_num [inertia, momentumPolhode, momentumSphere, energyEllipsoid, dotProduct,
        Fin.sum_univ_three, funext_iff, Fin.forall_fin_succ]
  obtain ⟨γ, init, ode, ran, ends⟩ := separatrix_orbit (a := 1) (b := 3 / 2) (c := 3)
    (r := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ mem
  refine ⟨γ, init, ode, ?_, ?_, ends⟩
  · apply (hasDerivAt_pi.mp (ode 0) 1).congr_deriv
    rw [init]
    norm_num [momentumField, cross_apply]
    ring
  · intro t
    have h := mem_range_self (f := γ) t
    rw [ran] at h
    have no := (connectedComponentIn_subset _ _ h).2
    exact ⟨fun e => no (Or.inl e), fun e => no (Or.inr e)⟩

end PhyslibExtTest.Mechanics.PoinsotOrbits
