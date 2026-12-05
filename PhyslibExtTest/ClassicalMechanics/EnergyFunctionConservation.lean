/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.EnergyFunctionConservation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Regression tests for Lagrangian energy -/

open Set Matrix

noncomputable section

namespace PhyslibExtTest.EnergyFunctionConservation

private abbrev Config := Fin 1 → ℝ

/-- One-dimensional motion with unit velocity. -/
private def line (s : ℝ) : Config := fun _ => s

/-- A unit kinetic term plus an explicit time term. -/
private def drivenL (t : ℝ) (_ : Config) (v : Config) : ℝ := v 0 ^ 2 / 2 + t

/-- A natural Lagrangian with unit mass and potential three. -/
private def naturalL (_ : ℝ) (_ : Config) (v : Config) : ℝ :=
  1 / 2 * (v ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) - 3

/-- The Legendre energy evaluated at a given time, configuration and velocity. -/
private def energy (L : ℝ → Config → Config → ℝ) (t : ℝ) (x v : Config) : ℝ :=
  fderiv ℝ (fun w => L t x w) v v - L t x v

-- The explicit time term forces slope −1, while at speed two the natural energy is 2 + 3.
example (t : ℝ) :
    HasDerivAt (fun s => energy drivenL s (line s) (deriv line s)) (-1) t ∧
      energy naturalL t 0 (fun _ => 2) = 5 := by
  have hq : ContDiffOn ℝ 2 line univ :=
    (contDiff_pi' (fun _ : Fin 1 => contDiff_id) : ContDiff ℝ 2 line).contDiffOn
  have hV (s : ℝ) : deriv line s = fun _ => 1 := by
    have hd : HasDerivAt line (fun _ => 1) s := hasDerivAt_pi.mpr fun _ => hasDerivAt_id' s
    exact hd.deriv
  have hL : ContDiffOn ℝ 2 (fun p : ℝ × Config × Config => drivenL p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ univ) := by
    simp only [drivenL]
    fun_prop
  have hEL : ∀ s ∈ (univ : Set ℝ),
      deriv (fun r => fderiv ℝ (fun w => drivenL r (line r) w) (deriv line r)) s =
        fderiv ℝ (fun y => drivenL s y (deriv line s)) (line s) := by
    intro s _
    have hMom : (fun r => fderiv ℝ (fun w => drivenL r (line r) w) (deriv line r)) =
        fun _ => fderiv ℝ (fun w : Config => w 0 ^ 2 / 2) (fun _ => 1) := by
      funext r
      change fderiv ℝ (fun w : Config => w 0 ^ 2 / 2 + r) (deriv line r) = _
      rw [hV, fderiv_add_const]
    rw [hMom]
    simp [drivenL]
  have h := WantedExt.Physics.energy_function_derivative univ univ
    ⟨isOpen_univ, ordConnected_univ, univ_nonempty⟩ isOpen_univ drivenL hL line hq
    (fun _ _ => mem_univ _) hEL
  constructor
  · have hTime : deriv (fun s => drivenL s (line t) (deriv line t)) t = 1 :=
      ((hasDerivAt_id' t).const_add _).deriv
    have hEnergy := h.1 t (mem_univ t)
    rwa [hTime] at hEnergy
  · have hNatural := h.2.2 (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 3)
      (fun _ => isSymm_one) t 0 (fun _ => 2)
    change energy naturalL t 0 (fun _ => 2) = _ at hNatural
    rw [hNatural]
    norm_num [dotProduct, Fin.sum_univ_one]

end PhyslibExtTest.EnergyFunctionConservation
