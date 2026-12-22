/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Seven unreferenced energy readings identify the damping of every oscillatory ringdown.**
A real signal satisfies $x_{j+2}=p x_{j+1}-q x_j$ with $0<q<1$, $0<p^2<4q$, and the
initial pair is not zero. A detector reports only $g x_j^2+b$ with positive gain and an
arbitrary offset. Any second real recurrence of this form, with its own feedback, damping,
gain, offset and initial pair,
matching readings zero through six has the same $q$ and the same $p^2$. No favorable
initial phase or observed matrix-rank assumption is required. The sign of $p$ is not
meant to be identified from energy measurements.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses identification in a dynamical model.
Proved here: damping and feedback magnitude identification from uncalibrated squared readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem phaseless_ringdown_damping_inverse (p q g b P Q G B : ℝ) (x X : ℕ → ℝ)
    (qpos : 0 < q) (small : q < 1) (pn : p ≠ 0) (disc : p ^ 2 < 4 * q) (gp : 0 < g)
    (nontrivial : x 0 ≠ 0 ∨ x 1 ≠ 0) (rec : ∀ j, x (j + 2) = p * x (j + 1) - q * x j)
    (alt : ∀ j, X (j + 2) = P * X (j + 1) - Q * X j)
    (obs : ∀ j ≤ 6, g * (x j) ^ 2 + b = G * (X j) ^ 2 + B) : q = Q ∧ p ^ 2 = P ^ 2 := by
  let d := fun j => g*((x (j+1))^2-(x j)^2)
  let D := fun j => G*((X (j+1))^2-(X j)^2)
  have same j (h : j≤5) : d j=D j := by
    dsimp only [d,D]; linear_combination obs (j+1) (by omega)-obs j (by omega)
  have lift (a c k : ℝ) (y : ℕ → ℝ) (r : ∀ j,y (j+2)=a*y (j+1)-c*y j) (i : ℕ) :
      let z := fun j => k*((y (j+1))^2-(y j)^2)
      z (i+3)=c^3*z i-c*(a^2-c)*z (i+1)+(a^2-c)*z (i+2) := by
    intro z; dsimp only [z]; rw [r (i+2),r (i+1),r i]; ring
  let A := q^3-Q^3; let C := (p^2-q)-(P^2-Q); let H := Q*(P^2-Q)-q*(p^2-q)
  have elim i (h : i≤2) : A*d i+H*d (i+1)+C*d (i+2)=0 := by
    have f := lift p q g x rec i; have j := lift P Q G X alt i
    change d (i+3)=_ at f; change D (i+3)=Q^3*D i-Q*(P^2-Q)*D (i+1)+(P^2-Q)*D (i+2) at j
    rw [←same (i+3) (by omega),←same i (by omega),←same (i+1) (by omega),
      ←same (i+2) (by omega)] at j
    dsimp only [A,H,C,d] at *; linear_combination j-f
  let det := d 0*((d 2)*(d 4)-(d 3)^2)-d 1*(d 1*d 4-d 2*d 3)+d 2*(d 1*d 3-(d 2)^2)
  let E := (x 1)^2-p*x 0*x 1+q*(x 0)^2
  have ep : 0<E := by
    by_cases z : x 0=0
    · dsimp only [E]; rw [z]; have h := nontrivial.resolve_left (not_not.mpr z)
      nlinarith only [sq_pos_of_ne_zero h]
    · dsimp only [E]; nlinarith only [sq_nonneg (2*x 1-p*x 0),
        mul_pos (sub_pos.mpr disc) (sq_pos_of_ne_zero z)]
  have nz : 0<(1+q)^2-p^2 := by nlinarith only [disc,sq_nonneg (1-q)]
  have key : det=2*g^3*p^2*q^2*E^3*(1-q)*((1+q)^2-p^2) := by
    dsimp only [det,d,E]; rw [rec 3,rec 2,rec 1,rec 0]; ring
  have dp : 0<det := by
    rw [key]; have z := sub_pos.mpr small; have t := sq_pos_of_ne_zero pn; positivity
  have e₀ := elim 0 (by decide); have e₁ := elim 1 (by decide); have e₂ := elim 2 (by decide)
  norm_num1 at e₀ e₁ e₂
  have ac : A=0 := by
    apply (mul_right_cancel₀ dp.ne'); rw [zero_mul]; dsimp only [det]
    linear_combination (d 2*d 4-(d 3)^2)*e₀-(d 1*d 4-d 3*d 2)*e₁+(d 1*d 3-(d 2)^2)*e₂
  have cc : C=0 := by
    apply (mul_right_cancel₀ dp.ne'); rw [zero_mul]; dsimp only [det]
    linear_combination (d 1*d 3-(d 2)^2)*e₀-(d 0*d 3-d 1*d 2)*e₁+(d 0*d 2-(d 1)^2)*e₂
  change q^3-Q^3=0 at ac; change (p^2-q)-(P^2-Q)=0 at cc
  have factor : (q-Q)*(q^2+q*Q+Q^2)=0 := by linear_combination ac
  have pos : 0<q^2+q*Q+Q^2 := by nlinarith only [sq_nonneg (q+2*Q),sq_pos_of_pos qpos]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right pos.ne'); exact ⟨eq,by linarith⟩

end InformationTheory
