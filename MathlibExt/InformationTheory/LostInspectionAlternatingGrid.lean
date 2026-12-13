/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

/-- **With one lost inspection the unique four-threshold grid alternates long and short gaps.**
A uniform event time is bracketed by four ordered thresholds on a known interval. One
threshold is lost at an unknown position, and the surviving bracket is reported at its
midpoint. The integrated squared error of a bracket is proportional to its length cubed.
Over all nonnegative gaps with a fixed total, minimize the largest sum of cubes after any
one adjacent pair of gaps merges. In units in which a short optimal gap has length one,
the interval length is $3r+2$, where $r=(1+\sqrt{13})/3$. The sole minimizer has successive
gaps $r,1,r,1,r$; the adversary is indifferent among all four erasures at that grid.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, considers sampling from a uniform interval.
Proved here: the unique alternating inspection grid against one adversarial loss.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem lost_inspection_alternating_grid :
    let r := (1+Real.sqrt 13)/3
    let loss := fun a b c d e : ℝ => (![ (a+b)^3+c^3+d^3+e^3, a^3+(b+c)^3+d^3+e^3,
      a^3+b^3+(c+d)^3+e^3, a^3+b^3+c^3+(d+e)^3] : Fin 4 → ℝ)
    let R := 2*r^3+1+(r+1)^3
    (∀ j,loss r 1 r 1 r j=R) ∧ ∀ a b c d e : ℝ,0≤a → 0≤b → 0≤c → 0≤d → 0≤e →
      a+b+c+d+e=3*r+2 → ((∀ j,loss a b c d e j≤R) ↔ a=r ∧ b=1 ∧ c=r ∧ d=1 ∧ e=r) := by
  intro r loss R
  have sq := Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)
  have rp : 0<r := by dsimp only [r]; positivity
  have root : 3*r^2-2*r-4=0 := by dsimp only [r]; nlinarith only [sq]
  have equal j : loss r 1 r 1 r j=R := by fin_cases j <;> dsimp [loss,R] <;> ring
  refine ⟨equal,?_⟩; intro a b c d e ap bp cp dp ep sum; constructor
  · intro bound
    let T := fun x y : ℝ => (x-y)^2*(x+2*y)
    have ok x y (xp : 0≤x) (yp : 0<y) : 0≤T x y :=
      mul_nonneg (sq_nonneg _) (by linarith only [xp,yp])
    have zero x y (xp : 0≤x) (yp : 0<y) (z : T x y≤0) : x=y := by
      have eq := le_antisymm z (ok _ _ xp yp)
      have h := (mul_eq_zero.mp eq).resolve_right (by linarith only [xp,yp])
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    have cert : 2*(loss a b c d e 0-R)+(loss a b c d e 1-R)+(loss a b c d e 2-R)+
        2*(loss a b c d e 3-R)=4*T a r+3*T b 1+4*T c r+3*T d 1+4*T e r+
          2*T (a+b) (r+1)+T (b+c) (r+1)+T (c+d) (r+1)+2*T (d+e) (r+1) := by
      dsimp [loss,R,T]; linear_combination (12*r^2+6*(r+1)^2)*sum-3*(b+d-2)*root
    have z0 := bound 0; have z1 := bound 1; have z2 := bound 2; have z3 := bound 3
    have one : (0:ℝ)<1 := by norm_num
    have plus : 0<r+1 := by linarith
    have pos := And.intro (ok _ _ (add_nonneg ap bp) plus) (ok _ _ (add_nonneg bp cp) plus)
    have pos' := And.intro (ok _ _ (add_nonneg cp dp) plus) (ok _ _ (add_nonneg dp ep) plus)
    refine ⟨zero _ _ ap rp ?_,zero _ _ bp one ?_,zero _ _ cp rp ?_,
      zero _ _ dp one ?_,zero _ _ ep rp ?_⟩
    all_goals
      linarith only [cert,z0,z1,z2,z3,ok _ _ ap rp,ok _ _ bp one,ok _ _ cp rp,ok _ _ dp one,
        ok _ _ ep rp,pos.1,pos.2,pos'.1,pos'.2]
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ j; exact (equal j).le

end InformationTheory
