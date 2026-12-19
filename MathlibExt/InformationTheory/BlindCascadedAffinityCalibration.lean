/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **Three successive affinities calibrate a binary channel without labeled input laws.**
Two distinct Bernoulli sources have sign means $x,y$ strictly between minus one and one.
Pass each through zero, one, or two independent copies of the same symmetric bit channel.
Its unknown sign attenuation lies strictly between zero and one; write $r$ for the square
of that attenuation. At each depth observe only the affinity (sum of square roots of paired
probabilities) between the two resulting laws. Equivalently read twice its square minus one.
At squared attenuation $t$ this reading is $txy+\sqrt{(1-tx^2)(1-ty^2)}$. The three readings
strictly increase. Among all such experiments they identify $r$ and the two original means
up to interchanging the sources and reversing the sign convention for both simultaneously.
Neither ambiguity can be resolved from these readings.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 117, presents Hellinger distance by comparing square roots of masses.
Proved here: joint identification from three stages with an unknown attenuation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_cascaded_affinity_calibration (x y r X Y R : ℝ)
    (orig : |x| < 1 ∧ |y| < 1 ∧ x ≠ y ∧ r ∈ Set.Ioo (0 : ℝ) 1)
    (rival : |X| < 1 ∧ |Y| < 1 ∧ X ≠ Y ∧ R ∈ Set.Ioo (0 : ℝ) 1) :
    let F:=fun x y t : ℝ=>t*x*y+Real.sqrt ((1-t*x^2)*(1-t*y^2))
    let obs:=fun x y r=>(F x y 1,F x y r,F x y (r^2))
    F x y 1<F x y r ∧ F x y r<F x y (r^2) ∧
      (obs x y r=obs X Y R ↔ r=R ∧ ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X) ∨
        (x= -X ∧ y= -Y) ∨ (x= -Y ∧ y= -X))) := by
  intro F obs; obtain ⟨hx,hy,ne,rp,ru⟩:=orig; obtain ⟨hX,hY,Ne,Rp,Ru⟩:=rival
  have core u v (pu : |u|<1) (pv : |v|<1) (sep : u≠v) t (ht : t∈Set.Ioc (0:ℝ) 1) :
      -1<F u v t ∧ F u v t<1 ∧ 1-(F u v t)^2=t*(u^2+v^2-2*F u v t*(u*v)) := by
    have bound a (h : |a|<1) : 0<1-t*a^2 := by
      have k:=mul_pos (sub_pos.mpr (abs_lt.mp h).2) (show 0<1+a by linarith [(abs_lt.mp h).1])
      nlinarith only [k,mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg a)]
    have pos:=mul_pos (bound u pu) (bound v pv); let z:=Real.sqrt ((1-t*u^2)*(1-t*v^2))
    have sq : z^2=(1-t*u^2)*(1-t*v^2) := Real.sq_sqrt pos.le
    have pz : 0<z := Real.sqrt_pos.mpr pos
    have uv : |u*v|<1 := by
      rw [abs_mul]; nlinarith only [pu,mul_nonneg (abs_nonneg u) (sub_nonneg.mpr pv.le)]
    have cap : |t*u*v|<1 := by
      rw [mul_assoc,abs_mul,abs_of_pos ht.1]
      exact lt_of_le_of_lt (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg (u*v))]) uv
    have uvl:=abs_lt.mp cap; change -1<t*u*v+z ∧ t*u*v+z<1 ∧ _
    refine ⟨by linarith,?_,?_⟩
    · by_contra! bad; have k:=mul_nonneg (show 0≤z-(1-t*u*v) by linarith)
          (show 0≤z+(1-t*u*v) by linarith [uvl.2])
      nlinarith only [k,sq,mul_pos ht.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr sep))]
    · change 1-(t*u*v+z)^2=t*(u^2+v^2-2*(t*u*v+z)*(u*v)); linear_combination -sq
  have next t (h : t∈Set.Ioc (0:ℝ) 1) : F x y t<F x y (r*t) := by
    have h' : r*t∈Set.Ioc (0:ℝ) 1 := ⟨mul_pos rp h.1,
      (mul_le_of_le_one_left h.1.le ru.le).trans h.2⟩
    have a:=core x y hx hy ne t h; have b:=core x y hx hy ne (r*t) h'
    let A:=F x y t; let B:=F x y (r*t); let k:=r*t*x*y
    have pos : 0<1-A^2 := by
      have posA : A<1 := a.2.1
      have lowA : -1<A := a.1
      nlinarith only [mul_pos (sub_pos.mpr posA) (show 0<1+A by linarith)]
    have bh : k≤B := by dsimp only [B,F,k]; linarith [Real.sqrt_nonneg ((1-r*t*x^2)*(1-r*t*y^2))]
    change A<B; by_contra! bad
    have k1:=mul_nonneg (sub_nonneg.mpr bad) (show 0≤A+B-2*k by linarith)
    have e : B^2-2*k*B-(A^2-2*k*A)=(1-r)*(1-A^2) := by
      dsimp only [A,B,k]; linear_combination r*a.2.2-b.2.2
    nlinarith only [k1,e,mul_pos (sub_pos.mpr ru) pos]
  have mono:=next 1 ⟨by norm_num,le_rfl⟩; rw [mul_one] at mono
  have mono':=next r ⟨rp,ru.le⟩; rw [←sq] at mono'
  refine ⟨mono,mono',?_⟩; constructor
  · intro obsEq; obtain ⟨c0,rest⟩:=Prod.mk.inj obsEq; obtain ⟨c1,c2⟩:=Prod.mk.inj rest
    let a:=F x y 1; let b:=F x y r; let c:=F x y (r^2)
    let L:=(c-b)*(1-a^2); let M:=(c-a)*(1-b^2); let N:=(b-a)*(1-c^2)
    have algebra s P S (e0 : 1-a^2=S-2*a*P) (e1 : 1-b^2=s*(S-2*b*P))
        (e2 : 1-c^2=s^2*(S-2*c*P)) : L*s^2-M*s+N=0 := by
      dsimp only [L,M,N]; linear_combination (c-b)*s^2*e0-(c-a)*s*e1+(b-a)*e2
    have h0:=core x y hx hy ne 1 (by constructor <;> norm_num)
    have h1:=(core x y hx hy ne r ⟨rp,ru.le⟩).2.2
    have h2:=(core x y hx hy ne (r^2)
      ⟨by positivity,by nlinarith [mul_pos rp (sub_pos.mpr ru)]⟩).2.2
    have g0:=(core X Y hX hY Ne 1 (by constructor <;> norm_num)).2.2
    have g1:=(core X Y hX hY Ne R ⟨Rp,Ru.le⟩).2.2
    have g2:=(core X Y hX hY Ne (R^2)
      ⟨by positivity,by nlinarith [mul_pos Rp (sub_pos.mpr Ru)]⟩).2.2
    rw [←c0] at g0; rw [←c1] at g1; rw [←c2] at g2; rw [one_mul] at g0
    have eq0:=h0.2.2; rw [one_mul] at eq0
    have e:=algebra r _ _ eq0 h1 h2; have g:=algebra R _ _ g0 g1 g2
    change a<b at mono; change b<c at mono'
    have pos : 0<L := mul_pos (sub_pos.mpr mono') (by
      nlinarith only [mul_pos (show 0<1-a by linarith [h0.2.1]) (show 0<1+a by linarith [h0.1])])
    have neg : L-M+N<0 := by
      dsimp only [L,M,N]
      nlinarith only [mul_pos (mul_pos (sub_pos.mpr mono) (sub_pos.mpr mono'))
        (sub_pos.mpr (mono.trans mono'))]
    have sc : r=R := by
      by_contra neq
      have sum : (r-R)*(L*(r+R)-M)=0 := by linear_combination e-g
      have m:=(mul_eq_zero.mp sum).resolve_left (sub_ne_zero.mpr neq)
      have q : L*(1-r)*(1-R)=L-M+N := by linear_combination (r-1)*m-e
      linarith [mul_pos (mul_pos pos (sub_pos.mpr ru)) (sub_pos.mpr Ru)]
    rw [←sc] at g1; have k:=mul_left_cancel₀ rp.ne' (h1.symm.trans g1)
    have pr : x*y=X*Y := by
      apply mul_left_cancel₀ (sub_pos.mpr mono).ne'
      change 1-a^2=_ at eq0 g0; change _-2*b*_=_-2*b*_ at k
      linear_combination (g0-eq0-k)/2
    have ss : x^2+y^2=X^2+Y^2 := by rw [←pr] at g0; linarith only [eq0,g0]
    have signs (u v : ℝ) (h : u^2=v^2) : u=v ∨ u= -v := by
      have k : (u-v)*(u+v)=0 := by linear_combination h
      rcases mul_eq_zero.mp k with k|k <;> [left; right] <;> linarith
    have s:=signs (x+y) (X+Y) (by nlinarith only [ss,pr]); have d:=signs (x-y) (X-Y)
      (by nlinarith only [ss,pr]); refine ⟨sc,?_⟩
    rcases s with s|s <;> rcases d with d|d
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith⟩))
  · rintro ⟨rfl,h|h|h|h⟩ <;> rcases h with ⟨rfl,rfl⟩ <;> dsimp only [obs,F] <;>
      simp [mul_comm,mul_left_comm]

end InformationTheory
