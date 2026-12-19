/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **After a covariance null, strides three and four give different calibration guarantees.**
A stationary signal has correlations $(-s)^n$ at lag $n$, with $0<s<1$. On a grid of stride $n$,
average each adjacent pair with weights $u,1-u$ and read the covariance of consecutive averages.
The readout has one common unknown positive scale and no offset. A zero reading at stride one
forces $u(1-u)=s/(1+s)^2$, realizable by $u=s/(1+s)$. Compare models satisfying this null.
Strides two and four can hide a different magnitude with a recalibrated positive scale precisely
when $4s^3-3s^2+2s-1$ is nonzero. There is at most one such rival magnitude. Using strides two
and three instead identifies both the magnitude and the scale everywhere. The two averaging
weights themselves remain interchangeable.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Example 33.8, p. 641, relates mixing to geometric decay.
Proved here: the finite-stride ambiguity and the parity-sensitive repair after a covariance null.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem null_filter_retune_parity (s g : ℝ) (si : s ∈ Ioo (0 : ℝ) 1) (gp : 0 < g) :
    let cov:=fun (x v : ℝ) (n : ℕ) => (-x)^n+v*(1-(-x)^n)^2
    let v:=fun x : ℝ => x/(1+x)^2
    let fit:=fun (n : ℕ) x G => g*cov s (v s) 2=G*cov x (v x) 2 ∧ g*cov s (v s) n=G*cov x (v x) n
    (∀ z : ℝ,cov s z 1=0 ↔ z=v s) ∧ (s/(1+s))*(1-s/(1+s))=v s ∧
      ((∃ x∈Ioo (0:ℝ) 1,x≠s ∧ ∃ G>0,fit 4 x G) ↔ 4*s^3-3*s^2+2*s-1≠0) ∧
      (∀ x∈Ioo (0:ℝ) 1,∀ y∈Ioo (0:ℝ) 1,x≠s → y≠s → (∃ G>0,fit 4 x G) → (∃ H>0,fit 4 y H) → x=y) ∧
      ∀ x∈Ioo (0:ℝ) 1,∀ G>0,(fit 3 x G ↔ x=s ∧ G=g) := by
  intro cov v fit; obtain ⟨sp,su⟩:=si
  let A:=fun x=>cov x (v x) 2; let F:=fun x : ℝ=>1-x+x^2-x^3+x^4
  let J:=fun x : ℝ=>(1-x)*(1-x^4)/(1+x^3)
  have apos x (xp : 0<x) : 0<A x := by
    dsimp only [A,cov,v]
    apply add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (neg_ne_zero.mpr xp.ne')); positivity
  have id4 x (xp : 0<x) : cov x (v x) 4=A x*F x := by dsimp only [A,F,cov,v]; field_simp; ring
  have id3 x (xp : 0<x) : cov x (v x) 3=A x*J x := by dsimp only [A,J,cov,v]; field_simp; ring
  have test x (xp : 0<x) : (∃ G>0,fit 4 x G) ↔ F x=F s := by
    constructor
    · rintro ⟨G,_,e,h⟩; rw [id4 _ xp,id4 _ sp] at h; change g*A s=G*A x at e
      apply mul_left_cancel₀ (mul_pos gp (apos _ sp)).ne'; linear_combination -h+F x*e
    · intro e
      let G:=g*A s/A x; have pp:=apos _ xp; have t : G*A x=g*A s := div_mul_cancel₀ _ pp.ne'
      exact ⟨G,div_pos (mul_pos gp (apos _ sp)) pp,t.symm,
        by rw [id4 _ sp,id4 _ xp,e]; linear_combination -F s*t⟩
  let K:=fun x : ℝ=>s^3+s^2*x+s*x^2+x^3-s^2-s*x-x^2+s+x-1
  have diff x : F x-F s=(x-s)*K x := by dsimp [F,K]; ring
  have mono : StrictMono K := by
    intro x y xy; have pp : 0<((s+x+y-1)^2+s^2+x^2+y^2+1)/2 := by positivity
    dsimp only [K]; nlinarith only [mul_pos (sub_pos.mpr xy) pp]
  have root : ∃ x∈Ioo (0:ℝ) 1,K x=0 := by
    have l : K 0<0 := by
      dsimp [K]; nlinarith only [mul_pos (sub_pos.mpr su) (show 0<1+s^2 by positivity)]
    have r : 0<K 1 := by dsimp [K]; nlinarith only [mul_pos sp (show 0<1+s^2 by positivity)]
    have ct : Continuous K := by dsimp [K]; fun_prop
    obtain ⟨x,box,e⟩:=intermediate_value_Icc (zero_le_one : (0:ℝ)≤1) ct.continuousOn ⟨l.le,r.le⟩
    exact ⟨x,⟨lt_of_le_of_ne box.1 (by rintro rfl; linarith),
      lt_of_le_of_ne box.2 (by rintro rfl; linarith)⟩,e⟩
  have diag : K s=4*s^3-3*s^2+2*s-1 := by dsimp [K]; ring
  have hit x (xp : 0<x) (ne : x≠s) : (∃ G>0,fit 4 x G) ↔ K x=0 := by
    rw [test _ xp,←sub_eq_zero,diff,mul_eq_zero]; exact or_iff_right (sub_ne_zero.mpr ne)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z; dsimp only [cov,v]; field_simp; constructor <;> intro e <;> linear_combination e
  · dsimp only [v]; field_simp; ring
  · rw [←diag]; constructor
    · rintro ⟨x,xi,ne,f⟩ h; exact ne (mono.injective (((hit _ xi.1 ne).mp f).trans h.symm))
    · intro e; obtain ⟨x,xi,z⟩:=root; have ne : x≠s := fun h=>e (h ▸ z)
      exact ⟨x,xi,ne,(hit _ xi.1 ne).mpr z⟩
  · intro x xi y yi nx ny a b
    exact mono.injective (((hit _ xi.1 nx).mp a).trans ((hit _ yi.1 ny).mp b).symm)
  · intro x xi G GG; constructor
    · rintro ⟨e,h⟩; rw [id3 _ sp,id3 _ xi.1] at h; change g*A s=G*A x at e
      have same : J x=J s := by
        apply mul_left_cancel₀ (mul_pos gp (apos _ sp)).ne'; linear_combination -h+J x*e
      have anti : StrictAntiOn J (Ioo 0 1) := by
        intro a ha b hb lt; have ap:=ha.1; have bp:=hb.1; dsimp only [J]
        have nb : 0<(1-b)*(1-b^4) := mul_pos (sub_pos.mpr hb.2)
          (sub_pos.mpr (pow_lt_one₀ hb.1.le hb.2 (by decide)))
        have nums : (1-b)*(1-b^4)<(1-a)*(1-a^4) := by
          apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 1-b<1-a by linarith)
            (sub_pos.mpr (pow_lt_one₀ hb.1.le hb.2 (by decide))))
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ ha.1.le lt.le 4) 1)
            (sub_nonneg.mpr ha.2.le)
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (show 1+a^3≤1+b^3 by linarith only [pow_le_pow_left₀ ha.1.le lt.le 3]) nb.le)
        exact mul_lt_mul_of_pos_right nums (by positivity)
      have xx:=anti.injOn xi ⟨sp,su⟩ same; subst x
      exact ⟨rfl,mul_right_cancel₀ (apos _ sp).ne' e.symm⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end InformationTheory
