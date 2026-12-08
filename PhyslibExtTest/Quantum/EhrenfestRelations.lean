/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Quantum.EhrenfestRelations
import Mathlib.Analysis.Calculus.MeanValue

/-! # Ehrenfest relations tests

Corollaries of `PhyslibExt.Physics.ehrenfest_relations` and a concrete
zero-amplitude instance checking the statement applies.

## Main results

* `PhyslibExtTest.Quantum.EhrenfestRelations.norm_is_const`: the unnormalized
  norm integral is constant in time for any solution.
* `PhyslibExtTest.Quantum.EhrenfestRelations.momentum_is_real`: the momentum
  integral equals the coercion of its real part.
* `PhyslibExtTest.Quantum.EhrenfestRelations.zero_solution`: the statement
  applies to the zero solution with zero potential.
-/

namespace PhyslibExtTest.Quantum.EhrenfestRelations

open MeasureTheory Quantum.FiniteState

theorem norm_is_const (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x)
    (t₁ t₂ : ℝ) :
    (∫ x : ℝ, ‖ψ t₁ x‖ ^ 2) = ∫ x : ℝ, ‖ψ t₂ x‖ ^ 2 := by
  obtain ⟨hN, -, -, hPt⟩ :=
    PhyslibExt.Physics.ehrenfest_relations m ℏ hm hℏ V hV ψ hψ hSchrodinger
  have hN' : Differentiable ℝ (fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2) := hN
  have hderiv : ∀ t, deriv (fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2) t = 0 := by
    intro t
    exact (hPt t).2.2.1.deriv
  exact is_const_of_deriv_eq_zero hN' hderiv t₁ t₂

theorem momentum_is_real (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x)
    (t : ℝ) :
    (∫ x : ℝ, star (ψ t x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)) =
      ((((∫ x : ℝ, star (ψ t x) *
        ((ℏ : ℂ) * momentumOperator.op
          ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)).re : ℝ)) : ℂ) := by
  obtain ⟨-, -, -, hPt⟩ :=
    PhyslibExt.Physics.ehrenfest_relations m ℏ hm hℏ V hV ψ hψ hSchrodinger
  have him := (hPt t).1
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · rw [Complex.ofReal_im]
    exact him

theorem zero_solution (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ) (t : ℝ) :
    HasDerivAt (fun _ => ∫ x : ℝ, ‖((0 : SchwartzMap ℝ ℂ) : ℝ → ℂ) x‖ ^ 2) 0 t ∧
    (∫ x : ℝ, star (((0 : SchwartzMap ℝ ℂ) : ℝ → ℂ) x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(((0 : SchwartzMap ℝ ℂ) : ℝ → ℂ)), ((0 : SchwartzMap ℝ ℂ)).differentiable⟩ x)).im =
      0 := by
  have hV : Function.HasTemperateGrowth (fun _ : ℝ => (0 : ℝ)) :=
    Function.HasTemperateGrowth.const 0
  have hψ : Differentiable ℝ (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) :=
    differentiable_const 0
  have hS : ∀ t x : ℝ, Complex.I * (ℏ : ℂ) *
      (deriv (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t y)) x +
          ((fun _ : ℝ => (0 : ℝ)) x : ℂ) * (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t x := by
    intro t x
    have hderiv0 : deriv (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t = 0 := by
      have hF : HasFDerivAt (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) 0 t :=
        hasFDerivAt_const (𝕜 := ℝ) 0 t
      have hfd := hF.fderiv
      change fderiv ℝ (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t 1 = 0
      rw [hfd]
      rfl
    rw [hderiv0]
    simp
  obtain ⟨-, -, -, hPt⟩ := PhyslibExt.Physics.ehrenfest_relations m ℏ hm hℏ _ hV _ hψ hS
  exact ⟨(hPt t).2.2.1, (hPt t).1⟩

end PhyslibExtTest.Quantum.EhrenfestRelations
