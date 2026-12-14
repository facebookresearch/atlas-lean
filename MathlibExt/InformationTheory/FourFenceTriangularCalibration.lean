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

/-- **Four threshold readings recover an uncalibrated triangular distribution.**
A symmetric triangular distribution has unknown support $[-l,h+r]$. Its CDF is measured through
an unknown real offset $b$ and positive gain, with $a>0$ the resulting quadratic coefficient.
Use thresholds $-1,1,h-1,h+1$, where $h>2$. In both candidate models the first pair lies on the
rising-density half and the second on the falling-density half: $l,r\ge1$ and
$|l-r|\le h-2$. The four raw readings identify both support endpoints, the offset and the
quadratic coefficient (hence the gain). At $h=2$, even two valid symmetric fits can disagree on
both the support width and the gain while giving the same readings.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise III.20, p. 334, for independent uniform draws. The triangular model
corresponds to a shifted sum of two such draws with a common scale.
Proved here: recovery from separated pairs of thresholds and ambiguity when the pairs touch.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_fence_triangular_calibration (h : ℝ) (gap : 2 < h) :
    let read := fun h a l r b : ℝ => (![b+a*(l-1)^2,b+a*(l+1)^2,
      b+a*(l+r+h)^2/2-a*(r+1)^2,b+a*(l+r+h)^2/2-a*(r-1)^2] : Fin 4 → ℝ)
    let fits := fun h a l r : ℝ => 0<a ∧ 1≤l ∧ 1≤r ∧ |l-r|≤h-2
    (∀ a l r b A L R B : ℝ, fits h a l r → fits h A L R →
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
      have pos := mul_pos (mul_pos ok.1 ok'.1) hp
      have aa := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (by positivity))
      subst A; have ll := mul_left_cancel₀ ok.1.ne' left; have rr := mul_left_cancel₀ ok.1.ne' right
      subst L; subst R; exact ⟨rfl,rfl,rfl,by linarith only [e0]⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl
  · refine ⟨by norm_num,by norm_num,?_⟩; funext i; fin_cases i <;> norm_num

end InformationTheory
