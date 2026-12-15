/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StochasticClimateEconomy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the stochastic climate–economy model

A concrete parameter set inhabits `Params`, so its sign conditions are
consistent. The damage exponent is evaluated on both sides of its threshold, the
Hotelling case is read off a vanishing exploration path, and an interior action
is admissible for the concrete parameters.
-/

namespace DomainsTest.Economics.StochasticClimateEconomy

open Domains.Economics.StochasticClimateEconomy

/-- A parameter set with the source's sign conditions and no Brownian exposure. -/
noncomputable def P : Params 1 where
  α := 1
  φ₀ := 1 / 2
  φ₁ := 2
  ψ₀ := 1
  ψ₁ := 1 / 2
  δ := 1
  κ := 1 / 2
  β := 1
  σK := 0
  σR := 0
  hα := by norm_num
  hφ₀ := by norm_num
  hφ₀' := by norm_num
  hφ₁ := by norm_num
  hψ₀ := by norm_num
  hψ₁ := by norm_num
  hψ₁' := by norm_num
  hδ := by norm_num
  hκ := by norm_num
  hκ' := by norm_num

/-- Below the threshold the damage exponent is the plain quadratic: at
`γ₁ = γ₂ = 1`, `γ̄ = 2` and `y = 1` it is `3/2`. -/
example : damageExponent 1 1 1 2 1 = 3 / 2 := by
  rw [damageExponent_of_lt (by norm_num)]
  norm_num

/-- At the threshold the extra term switches on but vanishes: at `y = γ̄ = 2` the
value is still the plain quadratic `4`. -/
example : damageExponent 1 1 1 2 2 = 4 := by
  rw [damageExponent_of_ge le_rfl]
  norm_num

/-- Beyond the threshold the extra term contributes: at `y = 3` it adds
`1 * (3 - 2)² / 2 = 1/2` to the quadratic's `3 + 9/2`. -/
example : damageExponent 1 1 1 2 3 = 8 := by
  rw [damageExponent_of_ge (by norm_num)]
  norm_num

/-- With exploration switched off and no Brownian exposure of reserves, the
reserves equation is `dR = -E dt`. -/
example (R E : ℝ) :
    P.reservesDrift R ((fun _ : ℝ => (0 : ℝ)) 0) E = -E ∧ P.reservesDiffusion R = 0 :=
  reservesDrift_of_hotelling (t := 0) ⟨fun _ => rfl, rfl⟩ R E

/-- An interior action is admissible: with `α = 1` and `φ₁ = 2`, consumption
`1 - 1/4 - 1/4` and emissions `1/2` are positive and `1 + 2 * (1/4) > 0`. -/
example : Action.Admissible P ⟨1 / 4, 1 / 4, 1 / 2⟩ := by
  refine ⟨by norm_num [P], by norm_num [P], by norm_num, by norm_num⟩

/-- The logarithm of damages adds the forcing's loading to the damage exponent:
with `Γ = id`, `β = 1` and loading `(2, 3)`, at `F = 1` it is `1 + 2 + 3`. -/
example : logDamages id 1 ![2, 3] 1 = 6 := by
  simp [logDamages]
  norm_num

/-- A model with no forcing, whose damage exponent is the identity. -/
noncomputable def M : Model 1 0 where
  P := P
  Γ := id
  ζK := fun _ => 1
  ζD := fun _ => ![0, 0]
  μζD := fun _ => ![0, 0]
  σζD := fun _ => 0
  μZ := fun z => z
  σZ := fun _ => 0

/-- The state equation is the source's, not a free function: the `F` entry of the
drift is emissions `E = e exp(r)`, which is what makes emissions costly in the
Hamiltonian. -/
example (x : State 0) (a : Action) :
    M.mu x a (Fin.castAdd 0 3) = a.e * Real.exp (logReserves x) := rfl

/-- The `log K` entry of the drift carries the capital adjustment term, so the
investment ratio enters the value function through the state. -/
example (x : State 0) (a : Action) :
    M.mu x a (Fin.castAdd 0 0)
      = 1 + (1 / 2 : ℝ) * Real.log (1 + 2 * a.i) - ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 / 2 :=
  rfl

/-- The `F` row of the diffusion matrix vanishes, since `dF = E dt` has no
Brownian term. -/
example (x : State 0) (l : Fin 1) : M.sigma x (Fin.castAdd 0 3) l = 0 := rfl

end DomainsTest.Economics.StochasticClimateEconomy
