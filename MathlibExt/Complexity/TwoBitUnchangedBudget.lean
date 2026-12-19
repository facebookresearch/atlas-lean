/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A fixed whole-word copy rate selects a clipped square-root noise allocation.**
A two-bit Walsh score has nonconstant coefficients $u,v,w$ on the first bit, second
bit and their interaction. Independent sign channels have nonnegative attenuations
$r,s\le1$. Fix the probability that neither bit changes to $c/4$. When the interaction
energy exceeds both singleton energies, the optimum for one-step score stability is
a square-root allocation clipped to its feasible interval. Within the feasible curve
the maximizing channel is unique, including when a constraint binds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.35, p. 63, studies noise in individual coordinates. The
optimal allocation between two independent coordinate noises at fixed exact-copy probability is
proved here. -/
theorem two_bit_unchanged_budget (u v w c : ℝ) (hu : u ^ 2 < w ^ 2) (hv : v ^ 2 < w ^ 2)
    (lo : 1 ≤ c) (hi : c ≤ 4) :
    let E := fun r (f : ℝ → ℝ) => ((1+r)*f 1+(1-r)*f (-1))/2
    let f := fun a b : ℝ => u*a+v*b+w*a*b
    let K := fun r s => E 0 fun a => E 0 fun b => E r fun x => E s fun y => f a b*f (a*x) (b*y)
    let A := w^2-u^2; let B := w^2-v^2; let l := max 1 (c/2); let h := min 2 c
    let z := sqrt (c*B/A); let x := max l (min h z)
    (1+(x-1))*(1+(c/x-1))=c ∧ x-1∈Icc (0:ℝ) 1 ∧ c/x-1∈Icc (0:ℝ) 1 ∧
      ∀ r∈Icc (0:ℝ) 1,∀ s∈Icc (0:ℝ) 1,(1+r)*(1+s)=c →
        K r s≤K (x-1) (c/x-1) ∧ (K r s=K (x-1) (c/x-1) ↔ r=x-1 ∧ s=c/x-1) := by
  intro E f K A B l h z x
  have pA : 0<A := sub_pos.mpr hu; have pB : 0<B := sub_pos.mpr hv
  have pc : 0<c := by linarith only [lo]
  have lh : l≤h := by
    dsimp only [l,h]; exact max_le (le_min (by norm_num) lo)
      (le_min (by linarith only [hi]) (by linarith only [pc]))
  have xl : l≤x := le_max_left _ _
  have xh : x≤h := max_le lh (min_le_left _ _)
  have xmin : 1≤x := (le_max_left _ _).trans xl; have xmax : x≤2 := xh.trans (min_le_left _ _)
  have px : 0<x := zero_lt_one.trans_le xmin
  have cx : c/x∈Icc (1:ℝ) 2 := ⟨(one_le_div px).mpr (xh.trans (min_le_right _ _)),
    (div_le_iff₀ px).mpr (by linarith only [(le_max_right 1 (c/2)).trans xl])⟩
  have pz : 0<z := sqrt_pos.mpr (div_pos (mul_pos pc pB) pA)
  have zz : A*z^2=c*B := by dsimp only [z]; rw [sq_sqrt (by positivity)]; field_simp
  have form r s : K r s=u^2*r+v^2*s+w^2*r*s := by dsimp only [K,E,f]; ring
  let cost := fun t : ℝ => A*t+c*B/t
  have reduce r s (p : 0<1+r) (eq : (1+r)*(1+s)=c) :
      K r s=w^2*c+w^2-u^2-v^2-cost (1+r) := by
    rw [form]; dsimp only [cost,A,B]; rw [←eq]; field_simp [p.ne']; ring
  have delta a b (pa : 0<a) (pb : 0<b) : (cost b-cost a)*(a*b)=A*(b-a)*(a*b-z^2) := by
    dsimp only [cost]; rw [←zz]; field_simp [pa.ne',pb.ne']; ring
  have dec a b (pa : 0<a) (ab : a<b) (bz : b≤z) : cost b<cost a := by
    have pb := pa.trans ab
    have d := delta a b pa pb
    have v : a*b<z^2 := by
      calc a*b < b*b := mul_lt_mul_of_pos_right ab pb
           _ ≤ z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr bz) (add_pos pz pb).le]
    apply sub_neg.mp; apply neg_of_mul_neg_left _ (mul_pos pa pb).le
    rw [d]; exact mul_neg_of_pos_of_neg (mul_pos pA (sub_pos.mpr ab)) (sub_neg.mpr v)
  have inc a b (za : z≤a) (ab : a<b) : cost a<cost b := by
    have pa := pz.trans_le za; have pb := pa.trans ab
    have v : z^2<a*b := by
      calc z^2 ≤ a*a := by nlinarith only [mul_nonneg (sub_nonneg.mpr za) (add_pos pz pa).le]
           _ < a*b := mul_lt_mul_of_pos_left ab pa
    apply sub_pos.mp; apply pos_of_mul_pos_left _ (mul_pos pa pb).le
    rw [delta a b pa pb]; exact mul_pos (mul_pos pA (sub_pos.mpr ab)) (sub_pos.mpr v)
  have cp : (1+(x-1))*(1+(c/x-1))=c := by field_simp [px.ne']; ring
  refine ⟨cp,⟨by linarith only [xmin],by linarith only [xmax]⟩,
    ⟨by linarith only [cx.1],by linarith only [cx.2]⟩,?_⟩
  intro r hr s hs prod; let y := 1+r; have py : 0<y := by dsimp only [y]; linarith only [hr.1]
  have yl : l≤y := max_le (by dsimp only [y]; linarith only [hr.1])
    (by dsimp only [y]; nlinarith only [prod,mul_nonneg py.le (sub_nonneg.mpr hs.2)])
  have yh : y≤h := le_min (by dsimp only [y]; linarith only [hr.2])
    (by dsimp only [y]; nlinarith only [prod,mul_nonneg py.le hs.1])
  have compare (ne : y≠x) : cost x<cost y := by
    rcases lt_or_gt_of_ne ne with t|t
    · have xz : x≤z := by
        rcases le_total l (min h z) with v|v
        · dsimp only [x]; rw [max_eq_right v]; exact min_le_right _ _
        · dsimp only [x] at t; rw [max_eq_left v] at t; exact False.elim (not_lt_of_ge yl t)
      exact dec y x py t xz
    · have zx : z≤x := by
        rcases le_total z h with v|v
        · dsimp only [x]; rw [min_eq_right v]; exact le_max_right _ _
        · dsimp only [x] at t; rw [min_eq_left v,max_eq_right lh] at t
          exact False.elim (not_lt_of_ge yh t)
      exact inc x y zx t
  rw [reduce r s py prod,reduce _ _ (by linarith only [px]) cp,show 1+(x-1)=x by ring]
  by_cases e : y=x
  · change 1+r=x at e; rw [e] at prod ⊢
    have v : 1+s=c/x := (eq_div_iff px.ne').mpr (by linarith only [prod])
    exact ⟨le_rfl,⟨fun _ => ⟨by linarith only [e],by linarith only [v]⟩,fun _ => rfl⟩⟩
  · have w := compare e; change cost x<cost (1+r) at w
    refine ⟨by linarith only [w],⟨fun h => False.elim (by linarith only [w,h]),?_⟩⟩
    rintro ⟨u,_⟩; exact False.elim (e (by dsimp only [y]; linarith only [u]))

end MathlibExt.Probability
