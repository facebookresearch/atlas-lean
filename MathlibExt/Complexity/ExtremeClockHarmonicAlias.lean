/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

private theorem removeClockModes {I : Type} [Fintype I] (c z : I → ℝ) (N : ℕ)
    (h : ∀ j < N, (∑ i, c i * z i ^ j) = 0) (s : List ℝ) (j : ℕ) (bound : j + s.length < N) :
    (∑ i, c i * z i ^ j * (s.map (fun t => z i - t)).prod) = 0 := by
  induction s generalizing j with
  | nil => simpa using h j (by simpa using bound)
  | cons v s ih =>
    simp only [List.length_cons] at bound
    have f i : c i*z i^j*((z i-v)*(s.map (fun t => z i-t)).prod)=
        c i*z i^(j+1)*(s.map (fun t => z i-t)).prod-v*(c i*z i^j*(s.map
          (fun t => z i-t)).prod) := by
      rw [pow_succ]; ring
    simp only [List.map_cons,List.prod_cons]; simp_rw [f]
    rw [sum_sub_distrib,←mul_sum,ih _ (by omega),ih _ (by omega),mul_zero,sub_zero]

/-- **An equal-rate pair can mimic an unequal-rate first-or-last clock only at one resonance.**
Two independent clocks have per-tick survivals $0<y<x<1$; the alternative uses $0<u<1$ for
both. Each reporter secretly chooses the last completion with its own strictly interior
probability and the first otherwise. Allow any positive real gain for each reporter. At any
common nonnegative integer starting age, agreement on five consecutive survival readings forces
$u=x$, $y=x^2$, last-selection probabilities $1/2$ and $1/4$, and equal gains. Conversely those
conditions give agreement. Adding an independent copy of the longer-lived clock to the first
panel and duplicating a clock in the second then separates them at every positive integer age.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent sampling on a finite
positive alphabet. The clock-selection resonance is proved here. -/
theorem extreme_clock_harmonic_alias (x y u w W g G : ℝ) (py : 0 < y) (yx : y < x)
    (x1 : x < 1) (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hW : W ∈ Ioo (0 : ℝ) 1) (pg : 0 < g) (pG : 0 < G) (n : ℕ) :
    let R := fun g w x y (j : ℕ) => (g:ℝ)*(w*(x^j+y^j)+(1-2*w)*(x*y)^j)
    let T := fun w x y z (j : ℕ) =>
      let a : ℝ := x^j; let b : ℝ := y^j; let c : ℝ := z^j
      w*(a+b+c-a*b-b*c-a*c)+a*b*c
    let same := ∀ j<5,R g w x y (n+j)=R G W u u (n+j)
    (same ↔ u=x ∧ y=x^2 ∧ w=1/2 ∧ W=1/4 ∧ g=G) ∧
      (same → ∀ k : ℕ,0<k → T W u u u k<T w x x y k) := by
  intro R T same; have px := py.trans yx; have xy : x*y<y := by
    simpa using mul_lt_mul_of_pos_right x1 py
  have uu : u*u<u := by simpa using mul_lt_mul_of_pos_right hu.2 hu.1
  let c : Fin 5 → ℝ := ![g*w*x^n,g*w*y^n,g*(1-2*w)*(x*y)^n,-(G*(W+W)*u^n),-(G*(1-2*W)*(u*u)^n)]
  let z : Fin 5 → ℝ := ![x,y,x*y,u,u*u]
  have inv (agree : same) : u=x ∧ y=x^2 ∧ w=1/2 ∧ W=1/4 ∧ g=G := by
    have mom j (hj : j<5) : (∑ i,c i*z i^j)=0 := by
      have h := agree _ hj; dsimp only [R] at h; simp_rw [pow_add] at h
      simp [c,z,Fin.sum_univ_succ]; linear_combination h
    let f := fun (v : ℝ) (s : List ℝ) => (s.map (fun t => v-t)).prod
    have sum (s : List ℝ) (hs : s.length<5) :
        (g*w*x^n)*f x s+(g*w*y^n)*f y s+(g*(1-2*w)*(x*y)^n)*f (x*y) s=
          (G*(W+W)*u^n)*f u s+(G*(1-2*W)*(u*u)^n)*f (u*u) s := by
      have t := removeClockModes c z 5 mom s 0 (by simpa using hs)
      simp only [pow_zero,mul_one] at t; change (∑ i,c i*f (z i) s)=0 at t
      simp [c,z,Fin.sum_univ_succ] at t; linear_combination t
    have ix : x=u ∨ x=u*u := by
      have h := sum [y,x*y,u,u*u] (by simp)
      simp only [f,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        sub_self,zero_mul,mul_zero,
        mul_one,add_zero] at h
      by_contra! bad
      have ne : g*w*x^n*((x-y)*((x-x*y)*((x-u)*(x-u*u))))≠0 := by
        exact mul_ne_zero (mul_pos (mul_pos pg hw.1) (pow_pos px n)).ne'
          (mul_ne_zero (sub_ne_zero.mpr yx.ne') (mul_ne_zero (sub_ne_zero.mpr (xy.trans yx).ne')
            (mul_ne_zero (sub_ne_zero.mpr bad.1) (sub_ne_zero.mpr bad.2))))
      exact ne h
    have iy : y=u ∨ y=u*u := by
      have h := sum [x,x*y,u,u*u] (by simp)
      simp only [f,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sub_self,zero_mul,
        mul_zero,mul_one,zero_add,add_zero] at h
      by_contra! bad
      exact (mul_ne_zero (mul_pos (mul_pos pg hw.1) (pow_pos py n)).ne'
        (mul_ne_zero (sub_ne_zero.mpr yx.ne) (mul_ne_zero (sub_ne_zero.mpr xy.ne')
          (mul_ne_zero (sub_ne_zero.mpr bad.1) (sub_ne_zero.mpr bad.2))))) h
    have pair : u=x ∧ y=u*u := by
      rcases ix with i|i <;> rcases iy with j|j <;> constructor <;> linarith
    rcases pair with ⟨rfl,rfl⟩
    have h := sum [u,u*u] (by simp)
    simp only [f,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sub_self,zero_mul,
      mul_zero,mul_one,zero_add,add_zero] at h
    have p3 := mul_pos hu.1 (mul_pos hu.1 hu.1)
    have z3 := (mul_eq_zero.mp h).resolve_right (mul_ne_zero
      (sub_ne_zero.mpr (xy.trans yx).ne) (sub_ne_zero.mpr xy.ne))
    have ew := (mul_eq_zero.mp ((mul_eq_zero.mp z3).resolve_right
      (pow_pos p3 n).ne')).resolve_left pg.ne'
    have ew' : w=1/2 := by linarith only [ew]
    subst w
    have e := sum [u*u] (by simp)
    simp only [f,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sub_self,mul_zero,
      mul_one,add_zero] at e
    have eq1 : g/2=G*(W+W) := by
      apply mul_right_cancel₀ (pow_pos hu.1 n).ne'; apply mul_right_cancel₀ (sub_ne_zero.mpr uu.ne')
      linear_combination e
    have v := sum [u] (by simp)
    simp only [f,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sub_self,
      mul_zero,mul_one,zero_add] at v
    have eq2 : g/2=G*(1-2*W) := by
      apply mul_right_cancel₀ (pow_pos (mul_pos hu.1 hu.1) n).ne'
      apply mul_right_cancel₀ (sub_ne_zero.mpr uu.ne); linear_combination v
    have eg : g=G := by linarith only [eq1,eq2]
    subst G
    have z := (mul_eq_zero.mp (show g*(W-1/4)=0 by linear_combination -eq1/2)).resolve_left pg.ne'
    exact ⟨rfl,by ring,rfl,sub_eq_zero.mp z,rfl⟩
  refine ⟨⟨inv,?_⟩,?_⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ j _; dsimp only [R]; rw [sq]; ring
  · intro h k pk; obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := inv h
    dsimp only [T]; rw [pow_right_comm]; let a := u^k
    have pa : 0<a := pow_pos hu.1 _; have a1 : a<1 := pow_lt_one₀ hu.1.le hu.2 (by omega)
    change (1/4)*(a+a+a-a*a-a*a-a*a)+a*a*a<(1/2)*(a+a+a^2-a*a-a*a^2-a*a^2)+a*a*a^2
    nlinarith only [mul_pos (mul_pos pa (sub_pos.mpr a1))
      (show 0<1+4*a*(1-a) by nlinarith only [mul_pos pa (sub_pos.mpr a1)])]

end MathlibExt.Probability
