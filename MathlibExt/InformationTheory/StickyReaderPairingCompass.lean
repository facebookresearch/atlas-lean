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

/-- **A mixed-class repeat separates two reader pairings despite unknown persistence.**
Under a negative control, the two readers contribute positive-report masses $a,b$ and
negative-report masses $c,d$, summing to one. The positive control adds the same surplus
$s$ to each positive mass and subtracts it from each negative mass, with $0<s<\min(c,d)$.
Either pairing of positive and negative atoms defines two readers, each selected in
proportion to its total mass. One-use atom masses do not tell which pairing is correct.
In a repeat, keep the reader with positive probability $t$, otherwise redraw it, and draw
reports independently given the readers and controls. The three repeat covariances, on
two negative controls, a mixed pair, and two positive controls, identify both pairing and
persistence if the two positive masses differ and the two negative masses differ. No
individual control's covariance is assumed nonzero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.26, p. 179, concerns conditionally independent channel outputs.
Proved here: the fixed-surplus reader-pairing test with repeat persistence unknown.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sticky_reader_pairing_compass (a b c d s : ℝ) (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (dp : 0 < d) (ab : a ≠ b) (cd : c ≠ d) (sp : 0 < s) :
    let cov := fun (x y t : ℝ) => let u := a*y-b*x; let v := u+s*(b+y-a-x)
      let w := t/((a+x)*(b+y)); (w*u^2,w*u*v,w*v^2)
    let F := fun (swap : Bool) t => if swap then cov d c t else cov c d t
    ∀ (swap other : Bool) (t T : ℝ),0<t → 0<T →
      (F swap t=F other T ↔ swap=other ∧ t=T) := by
  intro cov F; let u := a*d-b*c; let v := u+s*(b+d-a-c)
  let U := a*c-b*d; let V := U+s*(b+c-a-d)
  have det : u*V-U*v=s*(a-b)*(c-d)*(a+b+c+d) := by dsimp only [u,U,v,V]; ring
  have nz : u*V-U*v≠0 := det ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero sp.ne' (sub_ne_zero.mpr ab))
    (sub_ne_zero.mpr cd)) (by positivity)
  let M := fun (k x y : ℝ) => (k*x^2,k*x*y,k*y^2)
  have cross k K (kp : 0<K) : M k u v≠M K U V := by
    intro eq; dsimp only [M] at eq; simp only [Prod.mk.injEq] at eq
    have impossible : K*(u*V-U*v)^2=0 := by
      linear_combination -v^2*eq.1+2*u*v*eq.2.1-u^2*eq.2.2
    exact (mul_pos kp (sq_pos_of_ne_zero nz)).ne' impossible
  have same x y k K (nn : x≠0 ∨ y≠0) (eq : M k x y=M K x y) : k=K := by
    dsimp only [M] at eq; simp only [Prod.mk.injEq] at eq; rcases nn with p|q
    · exact mul_right_cancel₀ (pow_ne_zero 2 p) eq.1
    · exact mul_right_cancel₀ (pow_ne_zero 2 q) eq.2.2
  have uv : u≠0 ∨ v≠0 := by by_contra! z; exact nz (by rw [z.1,z.2]; ring)
  have UV : U≠0 ∨ V≠0 := by by_contra! z; exact nz (by rw [z.1,z.2]; ring)
  have ca t : cov c d t=M (t/((a+c)*(b+d))) u v := rfl
  have cb t : cov d c t=M (t/((a+d)*(b+c))) U V := rfl
  intro swap other t T tp Tp; constructor
  · intro eq; cases swap <;> cases other <;>
      dsimp only [F,Bool.false_eq_true,ite_false,ite_true] at eq
    · rw [ca,ca] at eq; exact ⟨rfl,(div_left_inj₀ (by positivity)).mp (same _ _ _ _ uv eq)⟩
    · rw [ca,cb] at eq; exact (cross _ _ (by positivity) eq).elim
    · rw [cb,ca] at eq; exact (cross _ _ (by positivity) eq.symm).elim
    · rw [cb,cb] at eq; exact ⟨rfl,(div_left_inj₀ (by positivity)).mp (same _ _ _ _ UV eq)⟩
  · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
