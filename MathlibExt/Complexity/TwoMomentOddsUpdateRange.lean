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
open Finset Set
open scoped BigOperators

private theorem ratioEnvelope (A B b x : ℝ) (bottom : A + B * x ≠ 0) (knot : A + B * b ≠ 0) :
    x/(A+B*x)-((A+2*B*b)*x-B*x^2)/(A+B*b)^2=
      B^2*x*(x-b)^2/((A+B*x)*(A+B*b)^2) := by
  rw [div_sub_div _ _ bottom (pow_ne_zero 2 knot)]; congr 1; ring

/-- **Two prior moments give the sharp pooled range of an odds update.**
Multiply every prior's binary odds by $1+c$, where $c>0$. The mean prior probability
$m$ and its second moment $s$ are given with $m^2<s<m$. For every finite population, every possible
average updated probability lies between the two displayed endpoints. Conversely every value in that
closed interval is realized by a four-site population, allowing zero weights. Its endpoints use only
the two-point laws on $\{0,s/m\}$ and $\{(m-s)/(1-m),1\}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers coordinate-specific Bernoulli biases.
The sharp pooled odds-update interval under two moment constraints is proved here. -/
theorem two_moment_odds_update_range (m s c : ℝ) (hm : m ∈ Ioo (0 : ℝ) 1)
    (nonflat : m ^ 2 < s) (inside : s < m) (boost : 0 < c) :
    let f := fun x : ℝ => (1+c)*x/(1+c*x)
    let b := s/m; let a := (m-s)/(1-m)
    let L := (1+c)*m/(1+c*b); let H := 1-(1-m)/(1+c*a)
    (∀ {I : Type} [Fintype I] (p x : I → ℝ),(∀ i,0≤p i) → (∀ i,x i∈Icc (0:ℝ) 1) →
      (∑ i,p i)=1 → (∑ i,p i*x i)=m → (∑ i,p i*(x i)^2)=s →
        (∑ i,p i*f (x i))∈Icc L H) ∧ L<H ∧
      ∀ y∈Icc L H,∃ (w x : Fin 4 → ℝ),(∀ i,0≤w i ∧ x i∈Icc (0:ℝ) 1) ∧
        (∑ i,w i)=1 ∧ (∑ i,w i*x i)=m ∧ (∑ i,w i*(x i)^2)=s ∧ (∑ i,w i*f (x i))=y := by
  intro f b a L H
  have pm := hm.1; have h1 := hm.2; have ms : 0<1-m := sub_pos.mpr h1
  have ps := (sq_nonneg m).trans_lt nonflat
  have pb : 0<b := div_pos ps pm; have sb : b<1 := (div_lt_one pm).mpr inside
  have mb : m<b := (lt_div_iff₀ pm).mpr (by nlinarith only [nonflat])
  have pa : 0<a := div_pos (sub_pos.mpr inside) ms
  have am : a<m := (div_lt_iff₀ ms).mpr (by nlinarith only [nonflat])
  have bm : b*m=s := div_mul_cancel₀ _ pm.ne'; have A : a*(1-m)=m-s := div_mul_cancel₀ _ ms.ne'
  have oneA := add_pos one_pos (mul_pos boost pa); have oneB := add_pos one_pos (mul_pos boost pb)
  let Q := fun t v z x : ℝ => ((t+2*v*z)*x-v*x^2)/(t+v*z)^2
  have env t v k x (px : 0≤x) (den : 0<t+v*x) (dz : t+v*k≠0) : Q t v k x≤x/(t+v*x) := by
    have eq := ratioEnvelope t v k x den.ne' dz; apply sub_nonneg.mp; rw [eq]; positivity
  have avg {I : Type} [Fintype I] (p x : I → ℝ) (t v k : ℝ) :
      (∑ i,p i*Q t v k (x i))=((t+2*v*k)*(∑ i,p i*x i)-v*(∑ i,p i*(x i)^2))/(t+v*k)^2 := by
    dsimp only [Q]; rw [mul_sum,mul_sum,←sum_sub_distrib,Finset.sum_div]; apply sum_congr rfl
    intro i hi; ring
  have bound {I : Type} [Fintype I] (p x : I → ℝ) (pn : ∀ i,0≤p i)
      (range : ∀ i,x i∈Icc (0:ℝ) 1) (mass : ∑ i,p i=1) (mean : ∑ i,p i*x i=m)
      (second : ∑ i,p i*(x i)^2=s) : (∑ i,p i*f (x i))∈Icc L H := by
    have lower := sum_le_sum (s := univ) (f := fun i => (1+c)*(p i*Q 1 c b (x i)))
      (g := fun i => p i*f (x i)) (fun i _ => by
        have le := env 1 c b (x i) (range i).1 (by have := (range i).1; positivity) oneB.ne'
        dsimp only [f]
        calc _ = (p i*(1+c))*Q 1 c b (x i) := by ring
             _ ≤ (p i*(1+c))*(x i/(1+c*x i)) := mul_le_mul_of_nonneg_left le
               (by have := pn i; positivity)
             _ = _ := by ring)
    rw [←mul_sum,avg,mean,second] at lower
    have lowerEq : (1+c)*((1+2*c*b)*m-c*s)/(1+c*b)^2=L := by
      dsimp only [L]; rw [←bm]; field_simp [oneB.ne']; ring
    let z := fun i => 1-x i
    have meanZ : ∑ i,p i*z i=1-m := by simp_rw [z,mul_sub,mul_one]; rw [sum_sub_distrib,mass,mean]
    have sqZ : ∑ i,p i*(z i)^2=1-2*m+s := by
      have pt i : p i*(z i)^2=p i-2*(p i*x i)+p i*(x i)^2 := by dsimp [z]; ring
      simp_rw [pt]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,mass,mean,second]
    have upper : (∑ i,p i*Q (1+c) (-c) (1-a) (z i))≤∑ i,p i*(1-f (x i)) := by
      apply sum_le_sum; intro i hi; apply mul_le_mul_of_nonneg_left _ (pn i)
      have den : 1+c+ -c*z i=1+c*x i := by dsimp [z]; ring
      have den0 : 0<1+c*x i := by have := (range i).1; positivity
      have le := env (1+c) (-c) (1-a) (z i) (sub_nonneg.mpr (range i).2) (den ▸ den0)
        (show 1+c+ -c*(1-a)≠0 by linarith only [oneA])
      apply le.trans_eq; rw [den]; dsimp only [f,z]; apply eq_sub_of_add_eq
      rw [←add_div]; apply (div_eq_iff den0.ne').mpr; ring
    simp_rw [mul_sub,mul_one] at upper; rw [sum_sub_distrib,mass,avg,meanZ,sqZ] at upper
    have eqU : ((1+c+2*(-c)*(1-a))*(1-m)-(-c)*(1-2*m+s))/(1+c+ -c*(1-a))^2=(1-m)/(1+c*a) := by
      rw [show 1+c+ -c*(1-a)=1+c*a by ring]; field_simp; linear_combination c*A
    rw [eqU] at upper; rw [←mul_div_assoc,lowerEq] at lower
    exact ⟨lower,by dsimp only [H]; linarith only [upper]⟩
  have gap : L<H := by
    have identity : (H-L)*((1+c*a)*(1+c*b))=c^2*a*(b-m) := by
      dsimp only [H,L]; field_simp [oneA.ne',oneB.ne']; linear_combination c*(A+bm)
    apply sub_pos.mp
    exact pos_of_mul_pos_left
      (identity ▸ mul_pos (mul_pos (sq_pos_of_pos boost) pa) (sub_pos.mpr mb))
      (mul_pos oneA oneB).le
  refine ⟨@bound,gap,?_⟩
  intro y hy; let u := m/b; let v := (1-m)/(1-a); let t := (y-L)/(H-L)
  let w := (![ (1-t)*(1-u),(1-t)*u,t*v,t*(1-v)] : Fin 4 → ℝ)
  let x := (![0,b,a,1] : Fin 4 → ℝ)
  have ur : 0<u := div_pos pm pb; have us : u<1 := (div_lt_one pb).mpr mb
  have ca : 0<1-a := sub_pos.mpr (am.trans h1); have vr : 0<v := div_pos ms ca
  have vs : v<1 := (div_lt_one ca).mpr (by linarith only [am])
  have tr : 0≤t := div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr gap.le)
  have ts : t≤1 := (div_le_one (sub_pos.mpr gap)).mpr (by linarith only [hy.2])
  have uv : u*b=m := div_mul_cancel₀ _ pb.ne'; have vv : v*(1-a)=1-m := div_mul_cancel₀ _ ca.ne'
  have lb : u*f b=L := by
    dsimp only [f,L]; rw [←mul_div_assoc,←uv]; congr 1; ring
  have ub : v*f a+(1-v)=H := by dsimp only [f,H]; field_simp; linear_combination -vv
  have eq := div_mul_cancel₀ (y-L) (sub_pos.mpr gap).ne'; change t*(H-L)=_ at eq
  refine ⟨w,x,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> dsimp [w,x] <;> constructor <;>
      first | positivity | constructor <;> linarith
  all_goals simp only [Fin.sum_univ_four]; dsimp [w,x]
  · ring
  · linear_combination (1-t)*uv-t*vv
  · linear_combination (1-t)*(b*uv+bm)-t*((a+1)*vv+A)
  · have z : f 0=0 := by simp [f]
    have o : f 1=1 := by dsimp [f]; field_simp
    rw [z,o]; linear_combination (1-t)*lb+t*ub+eq

end MathlibExt.Probability
