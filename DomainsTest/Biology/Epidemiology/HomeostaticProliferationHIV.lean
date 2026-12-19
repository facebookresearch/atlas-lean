/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HomeostaticProliferationHIV
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tests for the within-host HIV model with homeostatic proliferation: the infection-free
state is an equilibrium, the infected states solve the equilibrium quadratic, the two roots
have the products and sums Vieta gives, and the characteristic coefficients have the signs the
Routh–Hurwitz argument uses. -/

namespace DomainsTest.Biology.Epidemiology.HomeostaticProliferationHIV

open Domains.Biology.Epidemiology.HomeostaticProliferationHIV

variable (m : Params)

/-- The infection-free state is an equilibrium of the dimensionless system. -/
example : m.field m.uninfected = 0 := by
  funext j
  fin_cases j <;> simp [Params.field, Params.uninfected]

/-- At a state $(1, V, V)$ the infected-cell and virus equations are already satisfied. -/
example (V : ℝ) : m.field ![1, V, V] 1 = 0 ∧ m.field ![1, V, V] 2 = 0 := by
  constructor <;> simp [Params.field]

/-- A state $(1, V, V)$ is an equilibrium exactly when $V$ solves the equilibrium quadratic,
as long as the saturation factor does not vanish. -/
example (V : ℝ) (hV : 1 + m.β * V ≠ 0) :
    m.field ![1, V, V] 0 = 0 ↔ m.quadA * V ^ 2 + m.quadB * V + m.quadC = 0 := by
  rw [Params.field, Params.quadA, Params.quadB, Params.quadC]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  rw [show m.R0 + m.Rm / (1 + m.β * V) * 1 * V - 1 * V - 1 =
      (m.R0 * (1 + m.β * V) + m.Rm * V - V * (1 + m.β * V) - (1 + m.β * V)) / (1 + m.β * V) by
    field_simp, div_eq_zero_iff]
  simp only [hV, or_false]
  constructor <;> intro h <;> nlinarith [h]

/-- The two roots of the equilibrium quadratic multiply to $c/a$ when the discriminant is
nonnegative (Vieta). -/
example (h : 0 ≤ m.discriminant) :
    m.viralPlus * m.viralMinus = m.quadC / m.quadA := by
  have ha : m.quadA ≠ 0 := ne_of_gt m.β_pos
  have hs : Real.sqrt m.discriminant ^ 2 = m.discriminant := Real.sq_sqrt h
  rw [Params.viralPlus, Params.viralMinus, div_mul_div_comm, Params.discriminant] at *
  field_simp
  nlinarith [hs]

/-- The two roots add to $-b/a$ (Vieta). -/
example : m.viralPlus + m.viralMinus = -m.quadB / m.quadA := by
  have ha : m.quadA ≠ 0 := ne_of_gt m.β_pos
  rw [Params.viralPlus, Params.viralMinus]
  field_simp
  ring

/-- Above the threshold the constant coefficient of the quadratic is negative, so its roots
have opposite signs. -/
example (hR0 : 1 < m.R0) : m.quadC < 0 := by
  rw [Params.quadC]; linarith

/-- The coefficients $d_1$ and $d_2$ of the characteristic polynomial are positive, whatever
the parameters are. -/
example : 0 < m.charCoeff1 ∧ 0 < m.charCoeff2 := by
  refine ⟨mul_pos (by linarith [m.α₁_pos, m.α₂_pos]) m.R0_pos, ?_⟩
  rw [Params.charCoeff2]
  linarith [m.α₁_pos, m.α₂_pos, m.R0_pos]

/-- The stability condition of the source is exactly the positivity of the second Hurwitz
determinant. -/
example (V : ℝ) :
    m.charCoeff0 V < m.charCoeff1 * m.charCoeff2 ↔ 0 < m.hurwitzDet2 V := by
  rw [Params.hurwitzDet2, sub_pos]

/-- At the Hopf boundary the characteristic polynomial factors as
$(\eta^2 + d_1)(\eta + d_2)$. -/
example (V η : ℝ) (hD : m.hurwitzDet2 V = 0) :
    η ^ 3 + m.charCoeff2 * η ^ 2 + m.charCoeff1 * η + m.charCoeff0 V =
      (η ^ 2 + m.charCoeff1) * (η + m.charCoeff2) := by
  have h : m.charCoeff0 V = m.charCoeff1 * m.charCoeff2 := by
    rw [Params.hurwitzDet2] at hD; linarith
  rw [h]; ring

/-- The Jacobian at an infected equilibrium has the entries the source displays. -/
example (V : ℝ) :
    m.jacobianInfected V 0 0 = -m.R0 ∧ m.jacobianInfected V 1 2 = m.α₁ ∧
      m.jacobianInfected V 2 1 = m.α₂ ∧ m.jacobianInfected V 2 0 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end DomainsTest.Biology.Epidemiology.HomeostaticProliferationHIV
