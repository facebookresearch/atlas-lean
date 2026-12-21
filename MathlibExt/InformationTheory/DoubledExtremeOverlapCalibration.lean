/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set MeasureTheory

/-- **Doubling shared sampling slots calibrates overlap from two values of an integral model.**
For $a,b\in\mathbb N$, let $V(c)$ be the integral model of the statement: the sum of the two
triangle integrals at $c$ shared slots minus $1/((a+1)(b+1))$. Write $D=a+b+2$, $K=(a+1)(b+1)$
and $C=D(Y-2X)/(2(Y-X))$. For a positive integer $c$ with $2c\le\min(a,b)$, $X>0$ and real $g$,
the single effective scale $g$ is positive and fits both readings $gV(c)=X$ and $gV(2c)=Y$
exactly when $Y>2X$, $c=C$ and $g=XK(D-C)/C$. In the motivating sampling picture, two uniform
panels of sizes $a,b$ report their maxima and share $c$ draws; for draws on $[0,\theta]$ with
readout gains $u,v$ the effective scale is $\theta^2uv$, so the gains themselves are not
identified. The Lean starts from the two triangle integrals; it does not model random maxima
or prove that their covariance equals $V$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, poses sufficiency of a uniform sample maximum.
Proved here: the overlap and gain calibration from a change of shared sample slots.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem doubled_extreme_overlap_calibration (a b : ℕ) (X Y : ℝ) (xp : 0 < X) :
    let rect := fun (i j c : ℕ) => ∫ y in (0:ℝ)..1,∫ x in (0:ℝ)..y,x^i*y^(j-c)
    let V := fun c => rect a b c+rect b a c-1/(((a:ℝ)+1)*(b+1))
    let D := (a:ℝ)+b+2; let K := ((a:ℝ)+1)*(b+1)
    let C := D*(Y-2*X)/(2*(Y-X)); let G := X*K*(D-C)/C
    ∀ c : ℕ,0<c → 2*c≤min a b → ∀ g : ℝ,
      (0<g ∧ g*V c=X ∧ g*V (2*c)=Y) ↔ 2*X<Y ∧ (c:ℝ)=C ∧ g=G := by
  intro rect V D K C G c cp fit g
  have ai := le_trans fit (min_le_left _ _); have bi := le_trans fit (min_le_right _ _)
  have kp : 0<K := by dsimp only [K]; positivity
  have dp : 0<D := by dsimp only [D]; positivity
  have area i j t (tj : t≤j) : rect i j t=1/(((i:ℝ)+1)*(i+j-t+2)) := by
    dsimp only [rect]; have inside (y : ℝ) : (∫ x in (0:ℝ)..y,x^i*y^(j-t))=
        y^(i+1+(j-t))/((i:ℝ)+1) := by
      rw [intervalIntegral.integral_mul_const,integral_pow,pow_add y (i+1) (j-t)]; simp; ring
    simp_rw [inside,div_eq_mul_inv]; rw [intervalIntegral.integral_mul_const,integral_pow]
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, and_self,
      not_false_eq_true, zero_pow, sub_zero, Nat.cast_add, Nat.cast_one, one_div, mul_inv_rev,
      one_mul, mul_eq_mul_right_iff, inv_inj, inv_eq_zero]
    push_cast [Nat.cast_sub tj]; ring_nf; simp
  have form t (ta : t≤a) (tb : t≤b) : V t=(t:ℝ)/(K*(D-t)) := by
    dsimp only [V]; rw [area _ _ _ tb,area _ _ _ ta]; dsimp only [K,D]
    have eq : (b:ℝ)+a-t+2=a+b-t+2 := by ring
    have nz : 0<(a:ℝ)+b-t+2 := by
      have h : (t:ℝ)≤a := by exact_mod_cast ta
      linarith only [h,(Nat.cast_nonneg b : (0:ℝ)≤b)]
    rw [eq]; rw [show (a:ℝ)+b+2-t=a+b-t+2 by ring]; field_simp [nz.ne']; ring
  have cr : 0<(c:ℝ) := by exact_mod_cast cp
  have p₂ : 0<D-2*c := by
    dsimp only [D]
    have h : (2:ℝ)*c≤a := by exact_mod_cast ai
    linarith only [h,(Nat.cast_nonneg b : (0:ℝ)≤b)]
  have p₁ : 0<D-c := by linarith only [cr,p₂]
  rw [form c (by omega) (by omega),form (2*c) ai bi]; push_cast
  constructor
  · rintro ⟨gp,one,two⟩
    have f : g*c=X*(K*(D-c)) := by field_simp [kp.ne',p₁.ne'] at one; linarith only [one]
    have sec : g*(2*c)=Y*(K*(D-2*c)) := by field_simp [kp.ne',p₂.ne'] at two; linarith only [two]
    have m : Y*(D-2*c)=2*X*(D-c) := by apply (mul_right_cancel₀ kp.ne'); linarith only [f,sec]
    have z : 2*X<Y := by apply (mul_lt_mul_iff_left₀ p₂).mp; nlinarith only [m,mul_pos xp cr]
    have den : 0<Y-X := by linarith only [z,xp]
    have eq : (c:ℝ)=C := (eq_div_iff (by positivity)).mpr (by linarith only [m])
    exact ⟨z,eq,by dsimp only [G]; rw [←eq]; apply (eq_div_iff cr.ne').mpr; linarith only [f]⟩
  · rintro ⟨y,eq,rfl⟩; have py : 0<Y-X := by linarith only [y,xp]
    have diff := (eq_div_iff (b:=2*(Y-X)) (by positivity)).mp eq
    dsimp only [G]; rw [←eq]; refine ⟨by positivity,?_,?_⟩
    · field_simp
    · rw [show X*K*(D-c)/c*((2*c)/(K*(D-2*c)))=2*X*(D-c)/(D-2*c) by field_simp]
      apply (div_eq_iff p₂.ne').mpr; linarith only [diff]

end InformationTheory
