/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **The active fractions compatible with two detection visits.**
An inactive individual is never detected. Each active individual has its own visit probability
in $[l,h]$, $0<l<h\le1$, shared across two conditionally independent visits. Let $m>0$ be
the single-visit detection mass and $s>0$ the double detection mass. A proposed active
fraction $f$ is feasible exactly when $m^2/s\le f\le\min(1,((l+h)m-s)/(lh))$.
The interval may be empty. Every feasible fraction is realized by at most three positive
propensity levels: $l$, the active mean $m/f$, and $h$. Either variance endpoint is allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, poses a problem on conditionally iid Bernoulli
readings with a common latent bias. Proved here: sharp active-fraction bounds with a gap at zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_visit_active_fraction_range (l h m s : ℝ) (lp : 0 < l) (lh : l < h)
    (hu : h ≤ 1) (mp : 0 < m) (sp : 0 < s) :
    let I := Icc (m^2/s) (min 1 (((l+h)*m-s)/(l*h)))
    (∀ {ι : Type} [Fintype ι] (w x : ι → ℝ) (f : ℝ),f≤1 → (∀ i,0≤w i) →
      (∀ i,x i∈Icc l h) → (∑ i,w i)=f → (∑ i,w i*x i)=m → (∑ i,w i*(x i)^2)=s →
        f∈I ∧ m≤f) ∧ ∀ f : ℝ,f∈I ↔ ∃ a b c : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=f ∧ f≤1 ∧
      m/f∈Icc l h ∧ a*l+b*(m/f)+c*h=m ∧ a*l^2+b*(m/f)^2+c*h^2=s := by
  intro I; have hp := lp.trans lh; have ph := mul_pos lp hp
  have necessary {ι : Type} [Fintype ι] (w x : ι → ℝ) (f : ℝ) (fu : f≤1)
      (wp : ∀ i,0≤w i) (xi : ∀ i,x i∈Icc l h) (mass : ∑ i,w i=f)
      (avg : ∑ i,w i*x i=m) (mom : ∑ i,w i*x i^2=s) : f∈I ∧ m≤f := by
    have mf : m≤f := by
      rw [←avg,←mass]; apply sum_le_sum; intro i _
      exact mul_le_of_le_one_right (wp i) ((xi i).2.trans hu)
    have fp := mp.trans_le mf
    let z := m/f; have zf : z*f=m := div_mul_cancel₀ _ fp.ne'
    have row i : w i*(x i-z)^2=w i*x i^2-2*z*(w i*x i)+z^2*w i := by ring
    have var := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (wp i) (sq_nonneg (x i-z)))
    simp_rw [row] at var; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,avg,mom,mass] at var
    have cap i : w i*((x i-l)*(h-x i))=(l+h)*(w i*x i)-w i*x i^2-(l*h)*w i := by ring
    have nc := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (wp i)
      (mul_nonneg (sub_nonneg.mpr (xi i).1) (sub_nonneg.mpr (xi i).2)))
    simp_rw [cap] at nc; rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,avg,mom,mass] at nc
    refine ⟨⟨(div_le_iff₀ sp).mpr ?_,le_min fu ((le_div_iff₀ ph).mpr (by linarith only [nc]))⟩,mf⟩
    dsimp only [z] at var; field_simp [fp.ne'] at var; linarith only [var]
  refine ⟨necessary,?_⟩; intro f; constructor
  · rintro ⟨fmin,fmax⟩; have fp := (div_pos (sq_pos_of_pos mp) sp).trans_le fmin
    have low := (div_le_iff₀ sp).mp fmin
    have high := (le_div_iff₀ ph).mp (le_trans fmax (min_le_right _ _))
    let z := m/f; let V := s/f-z^2; let U := (z-l)*(h-z)
    have zf : z*f=m := div_mul_cancel₀ _ fp.ne'
    have vn : 0≤V := by dsimp only [V,z]; field_simp; linarith only [low]
    have vu : V≤U := by
      dsimp only [V,U,z]; field_simp; nlinarith only [mul_le_mul_of_nonneg_left high fp.le]
    have un := vn.trans vu
    have zi : z∈Icc l h := by
      constructor
      · by_contra! q
        exact (not_lt_of_ge un) (mul_neg_of_neg_of_pos (sub_neg.mpr q) (sub_pos.mpr (q.trans lh)))
      · by_contra! q
        exact (not_lt_of_ge un) (mul_neg_of_pos_of_neg (sub_pos.mpr (lh.trans q)) (sub_neg.mpr q))
    let g := V/U; have gp : 0≤g := div_nonneg vn un
    have gu : g≤1 := by
      rcases eq_or_lt_of_le un with e|e
      · dsimp only [g]; rw [←e,div_zero]; norm_num
      · exact (div_le_one e).mpr vu
    have gv : g*U=V := by
      rcases eq_or_lt_of_le un with e|e
      · rw [←e,mul_zero]; exact le_antisymm vn (by linarith only [e,vu])
      · exact div_mul_cancel₀ _ e.ne'
    let a := f*g*(h-z)/(h-l); let c := f*g*(z-l)/(h-l); let b := f*(1-g)
    have dl := sub_pos.mpr lh
    have aa : 0≤a := div_nonneg (mul_nonneg (mul_nonneg fp.le gp) (sub_nonneg.mpr zi.2)) dl.le
    have cc : 0≤c := div_nonneg (mul_nonneg (mul_nonneg fp.le gp) (sub_nonneg.mpr zi.1)) dl.le
    have mid : a*l^2+b*z^2+c*h^2=f*(z^2+g*U) := by dsimp only [a,b,c,U]; field_simp; ring
    refine ⟨a,b,c,aa,mul_nonneg fp.le (sub_nonneg.mpr gu),cc,?_,
      fmax.trans (min_le_left _ _),zi,?_,?_⟩
    · dsimp only [a,b,c]; field_simp; ring
    · change a*l+b*z+c*h=m; rw [←zf]; dsimp only [a,b,c]; field_simp; ring
    · change a*l^2+b*z^2+c*h^2=s; rw [mid,gv]; dsimp only [V]; field_simp; ring
  · rintro ⟨a,b,c,ap,bp,cp,sz,fu,zi,avg,mom⟩
    let w : Fin 3 → ℝ := ![a,b,c]; let x : Fin 3 → ℝ := ![l,m/f,h]
    apply (necessary w x f fu (by intro i; fin_cases i <;> simp [w,ap,bp,cp])
      (by intro i; fin_cases i <;> simp [x,zi,lh.le])
      (by simpa [w,Fin.sum_univ_succ,add_assoc] using sz)
      (by simpa [w,x,Fin.sum_univ_succ,add_assoc] using avg)
      (by simpa [w,x,Fin.sum_univ_succ,add_assoc] using mom)).1

end InformationTheory
