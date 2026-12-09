/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ImitationEnvironmentDynamics
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! Tests for the imitation–environment dynamics with the logistic imitation function
`g = Real.sigmoid`, `g(u) = 1 / (1 + e^(-u))`, and `β = ε = θ = 1`, for the payoffs of Liu, Cao
and Wu's Fig. 2 (`R₀ = 6, S₀ = 6, T₀ = 4, P₀ = 1, R₁ = 2, S₁ = 4, T₁ = 3, P₁ = 6`: interior
equilibrium `(1/2, 7/10)`, stable as `2 < 5/2`) and Fig. 3 (`R₀ = 2, S₀ = 9, T₀ = 1, P₀ = 7,
R₁ = 6, S₁ = 1, T₁ = 9, P₁ = 9`: interior equilibrium `(1/2, 3/14)`, unstable as `2 < 8/3`):
direct values of the payoffs and of the field, the interior equilibria, the equilibrium set, the
corner Jacobian at `(0, 0)` and the stability of every equilibrium. -/

@[expose] public section

open Set

namespace DomainsTest.Biology.Ecology.ImitationEnvironmentDynamics

open Domains.Biology.Ecology.ImitationEnvironmentDynamics MathlibExt.Analysis.ODE

/-- **Fig. 2 payoffs.** `R₀ = 6, S₀ = 6, T₀ = 4, P₀ = 1` and `R₁ = 2, S₁ = 4, T₁ = 3, P₁ = 6`. -/
def fig2 : Game := ⟨6, 6, 4, 1, 2, 4, 3, 6⟩

/-- **Fig. 3 payoffs.** `R₀ = 2, S₀ = 9, T₀ = 1, P₀ = 7` and `R₁ = 6, S₁ = 1, T₁ = 9, P₁ = 9`. -/
def fig3 : Game := ⟨2, 9, 1, 7, 6, 1, 9, 9⟩

theorem fig2_isDominanceReversal : fig2.IsDominanceReversal := by
  norm_num [Game.IsDominanceReversal, fig2]

theorem fig3_isDominanceReversal : fig3.IsDominanceReversal := by
  norm_num [Game.IsDominanceReversal, fig3]

theorem contDiff_one_sigmoid : ContDiff ℝ 1 Real.sigmoid :=
  _root_.contDiff_sigmoid.of_le le_top

theorem deriv_sigmoid_zero : deriv Real.sigmoid 0 = 1 / 4 := by
  rw [Real.deriv_sigmoid]
  norm_num

/-! ### Payoffs and field values -/

example : fig2.payoffC (1 / 2) 0 = 6 := by norm_num [Game.payoffC, fig2]

example : fig2.payoffD (1 / 2) 0 = 5 / 2 := by norm_num [Game.payoffD, fig2]

/- At the interior equilibrium of Fig. 2 both strategies earn `39/10`. -/
example : fig2.payoffC (1 / 2) (7 / 10) = 39 / 10 := by norm_num [Game.payoffC, fig2]

example : fig2.payoffD (1 / 2) (7 / 10) = 39 / 10 := by norm_num [Game.payoffD, fig2]

example : fig2.field Real.sigmoid 1 1 1 ![1 / 2, 0] =
    ![(Real.sigmoid (7 / 2) - Real.sigmoid (-(7 / 2))) / 4, 0] := by
  ext i
  fin_cases i <;> norm_num [Game.field, Game.payoffC, Game.payoffD, fig2]
  ring_nf

example : fig2.field Real.sigmoid 1 1 1 ![3 / 4, 1 / 2] 1 = 1 / 8 := by
  norm_num [Game.field_apply_one]

/-! ### Equilibria -/

theorem fig2_interiorEquilibrium : fig2.interiorEquilibrium 1 = ![1 / 2, 7 / 10] := by
  ext i
  fin_cases i <;> norm_num [Game.interiorEquilibrium, fig2]

theorem fig3_interiorEquilibrium : fig3.interiorEquilibrium 1 = ![1 / 2, 3 / 14] := by
  ext i
  fin_cases i <;> norm_num [Game.interiorEquilibrium, fig3]

example (y : Fin 2 → ℝ) (hy : y ∈ Icc (0 : Fin 2 → ℝ) 1) :
    fig2.field Real.sigmoid 1 1 1 y = 0 ↔ y = ![0, 0] ∨ y = ![1, 0] ∨ y = ![0, 1] ∨
      y = ![1, 1] ∨ y = ![1 / 2, 7 / 10] := by
  have h := fig2.local_stability fig2_isDominanceReversal Real.sigmoid_strictMono
    contDiff_one_sigmoid one_pos one_pos one_pos
  rw [← fig2_interiorEquilibrium]
  exact h.1 y hy

example : fig2.field Real.sigmoid 1 1 1 ![1 / 2, 7 / 10] = 0 := by
  have h := fig2.local_stability fig2_isDominanceReversal Real.sigmoid_strictMono
    contDiff_one_sigmoid one_pos one_pos one_pos
  have hsq : ![1 / 2, 7 / 10] ∈ Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨fun i => by fin_cases i <;> norm_num, fun i => by fin_cases i <;> norm_num⟩
  rw [← fig2_interiorEquilibrium] at hsq ⊢
  exact (h.1 _ hsq).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ### Stability -/

/- At `(0, 0)` the Jacobian is `diag(σ(5) - σ(-5), -1)`. -/
example : HasFDerivAt (fig2.field Real.sigmoid 1 1 1) (LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![Real.sigmoid 5 - Real.sigmoid (-5), 0; 0, -1])) ![0, 0] := by
  have h := (fig2.local_stability fig2_isDominanceReversal Real.sigmoid_strictMono
    contDiff_one_sigmoid one_pos one_pos one_pos).2.2.1.1
  have hm : (!![Real.sigmoid (1 * (fig2.S₀ - fig2.P₀)) - Real.sigmoid (1 * (fig2.P₀ - fig2.S₀)),
      0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.sigmoid 5 - Real.sigmoid (-5), 0; 0, -1] := by
    norm_num [fig2]
  rwa [hm] at h

example : ¬ IsLyapunovStable (fig2.field Real.sigmoid 1 1 1) ![0, 0] ∧
    ¬ IsLyapunovStable (fig2.field Real.sigmoid 1 1 1) ![1, 0] ∧
    ¬ IsLyapunovStable (fig2.field Real.sigmoid 1 1 1) ![0, 1] ∧
    ¬ IsLyapunovStable (fig2.field Real.sigmoid 1 1 1) ![1, 1] := by
  have h := fig2.local_stability fig2_isDominanceReversal Real.sigmoid_strictMono
    contDiff_one_sigmoid one_pos one_pos one_pos
  exact ⟨h.2.2.1.2.2, h.2.2.2.1.2.2, h.2.2.2.2.1.2.2, h.2.2.2.2.2.1.2.2⟩

/- The interior equilibrium of Fig. 2 is locally exponentially stable: `2 < 5/2`. -/
example : IsLocallyExponentiallyStable (fig2.field Real.sigmoid 1 1 1) ![1 / 2, 7 / 10] := by
  have h := fig2.local_stability fig2_isDominanceReversal Real.sigmoid_strictMono
    contDiff_one_sigmoid one_pos one_pos one_pos
  have hg0 : 0 < deriv Real.sigmoid 0 := by rw [deriv_sigmoid_zero]; norm_num
  rw [← fig2_interiorEquilibrium]
  exact (h.2.2.2.2.2.2 hg0).1 (by norm_num [fig2])

/- The interior equilibrium of Fig. 3 is not Lyapunov stable: `2 < 8/3`. -/
example : ¬ IsLyapunovStable (fig3.field Real.sigmoid 1 1 1) ![1 / 2, 3 / 14] := by
  have h := fig3.local_stability fig3_isDominanceReversal Real.sigmoid_strictMono
    contDiff_one_sigmoid one_pos one_pos one_pos
  have hg0 : 0 < deriv Real.sigmoid 0 := by rw [deriv_sigmoid_zero]; norm_num
  rw [← fig3_interiorEquilibrium]
  exact (h.2.2.2.2.2.2 hg0).2 (by norm_num [fig3])

end DomainsTest.Biology.Ecology.ImitationEnvironmentDynamics
