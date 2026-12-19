/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def fence (h a l r b : ℝ) : Fin 4 → ℝ :=
  ![b+a*(l-1)^2,b+a*(l+1)^2,b+a*(l+r+h)^2/2-a*(r+1)^2,b+a*(l+r+h)^2/2-a*(r-1)^2]

private noncomputable def jump (v : Fin 4 → ℝ) := (v 2+v 3-v 0-v 1)/2

private theorem jump_id (h a l r b : ℝ) :
    2 * a * jump (fence h a l r b) = a^2*(h^2-4)+2*a*h*(a*l+a*r)-(a*l-a*r)^2 := by
  simp [jump,fence]; ring

-- Interpretation (not part of the statement). For $l,r\ge1$ and $|l-r|\le h-2$, the four
-- readings below are the values $b+gF(x)$ at the thresholds $x=-1,1,h-1,h+1$ of the CDF $F$ of
-- the symmetric triangular distribution on $[-l,h+r]$, read through an offset $b$ and a positive
-- gain $g=a(l+r+h)^2/2$; the first pair of thresholds lies on the rising half of the density and
-- the second on the falling half. The theorem then says that the readings identify the support,
-- the offset and the gain, and that this fails when the inner thresholds touch ($h=2$).

/-- **Four quadratic readings determine their parameters.** Fix a real $h>2$. To real numbers
$a,l,r,b$ attach the four readings $b+a(l-1)^2$, $b+a(l+1)^2$, $b+a(l+r+h)^2/2-a(r+1)^2$ and
$b+a(l+r+h)^2/2-a(r-1)^2$. If $a>0$ and $A>0$, then $(a,l,r,b)$ and $(A,L,R,B)$ give the same
four readings if and only if $a=A$, $l=L$, $r=R$ and $b=B$. With $h=2$ in the readings instead,
this fails: $(a,l,r,b)=(1,1,1,0)$ and $(a,l,r,b)=(1/2,2,2,-1/2)$ both satisfy $a>0$, $l\ge1$,
$r\ge1$ and $|l-r|\le h-2$, and give the same four readings.

Source: derived here. -/
public theorem four_fence_triangular_calibration (h : ℝ) (gap : 2 < h) :
    let read := fun h a l r b : ℝ => (![b+a*(l-1)^2,b+a*(l+1)^2,
      b+a*(l+r+h)^2/2-a*(r+1)^2,b+a*(l+r+h)^2/2-a*(r-1)^2] : Fin 4 → ℝ)
    let fits := fun h a l r : ℝ => 0<a ∧ 1≤l ∧ 1≤r ∧ |l-r|≤h-2
    (∀ a l r b A L R B : ℝ, 0<a → 0<A →
      (read h a l r b=read h A L R B ↔ a=A ∧ l=L ∧ r=R ∧ b=B)) ∧
    (fits 2 1 1 1 ∧ fits 2 (1/2) 2 2 ∧ read 2 1 1 1 0=read 2 (1/2) 2 2 (-1/2)) := by
  dsimp only; constructor
  · intro a l r b A L R B ok ok'; constructor
    · intro eqn
      change fence h a l r b=fence h A L R B at eqn
      have e (i : Fin 4) := congrFun eqn i
      have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
      norm_num [fence] at e0 e1 e2 e3
      have left : a*l=A*L := by linear_combination (e1-e0)/4
      have right : a*r=A*R := by linear_combination (e3-e2)/4
      have cert := jump_id h a l r b; rw [eqn,left,right] at cert
      have zero : (a-A)*(a*A*(h^2-4)+(A*L-A*R)^2)=0 := by
        linear_combination a*(jump_id h A L R B)-A*cert
      have hp : 0<h^2-4 := by nlinarith [mul_pos (sub_pos.mpr gap) (show 0<h+2 by linarith)]
      have pos := mul_pos (mul_pos ok ok') hp
      have aa := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (by positivity))
      subst A; have ll := mul_left_cancel₀ ok.ne' left; have rr := mul_left_cancel₀ ok.ne' right
      subst L; subst R; exact ⟨rfl,rfl,rfl,by linarith only [e0]⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl
  · refine ⟨by norm_num,by norm_num,?_⟩; funext i; fin_cases i <;> norm_num

end InformationTheory
