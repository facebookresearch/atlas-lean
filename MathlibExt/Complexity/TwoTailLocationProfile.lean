/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

/-- **Profiled asymmetric Laplace likelihood cannot favor the interior of an empty gap.**
For positive probability weights on finitely many observations let $L,R$ be the mean
negative and positive deviations about a proposed mode. Optimizing the negative log
likelihood over two positive tail scales gives $1+\log((\sqrt L+\sqrt R)^2)$ when
both deviations are positive. The scales are unique. On a data-free interval with
observations strictly on both outer sides, each interior mode has a worse profiled
likelihood than the better endpoint, even though both scales may be refitted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
likelihood profile for a two-sided exponential with free location and separate tail scales is
proved here. -/
theorem two_tail_location_profile {I : Type*} [Fintype I] (p y : I → ℝ) (pp : ∀ i, 0 < p i) :
    let L := fun t => ∑ i,p i*max 0 (t-y i)
    let R := fun t => ∑ i,p i*max 0 (y i-t)
    let S := fun t => sqrt (L t)+sqrt (R t)
    let V := fun t => 1+log ((S t)^2)
    let N := fun t a b => log (a+b)+L t/a+R t/b
    (∀ t,0<L t → 0<R t → ∀ a>0,∀ b>0,V t≤N t a b ∧
      (V t=N t a b ↔ a=sqrt (L t)*S t ∧ b=sqrt (R t)*S t)) ∧
      ∀ l h, l<h → (∀ i,y i≤l ∨ h≤y i) → (∃ i,y i<l) → (∃ i,h<y i) →
        ∀ z∈Set.Ioo l h,min (V l) (V h)<V z := by
  classical
  intro L R S V N
  have nnL t : 0≤L t := sum_nonneg (fun i _ => mul_nonneg (pp i).le (le_max_left ..))
  have nnR t : 0≤R t := sum_nonneg (fun i _ => mul_nonneg (pp i).le (le_max_left ..))
  constructor
  · intro t l r a pa b pb; let u := sqrt (L t); let v := sqrt (R t); let s := a+b
    have pu : 0<u := sqrt_pos.mpr l; have pv : 0<v := sqrt_pos.mpr r
    have ps : 0<s := add_pos pa pb; have st : S t=u+v := rfl; have pS : 0<S t := add_pos pu pv
    have uu : u^2=L t := sq_sqrt l.le; have vv : v^2=R t := sq_sqrt r.le
    have cost : L t/a+R t/b-(S t)^2/s=(b*u-a*v)^2/(a*b*s) := by
      rw [←uu,←vv,st]; field_simp [pa.ne',pb.ne',ps.ne']; dsimp only [s]; ring
    have ge : (S t)^2/s≤L t/a+R t/b := by
      linarith only [cost,div_nonneg (sq_nonneg (b*u-a*v)) (mul_pos (mul_pos pa pb) ps).le]
    let x := (S t)^2/s; have px : 0<x := div_pos (sq_pos_of_pos pS) ps
    have lg : log x=log ((S t)^2)-log s := log_div (sq_pos_of_pos pS).ne' ps.ne'
    have low : V t≤N t a b := by
      dsimp only [V,N]; change _≤log s+_+_
      linarith only [log_le_sub_one_of_pos px,lg,ge]
    refine ⟨low,⟨?_,?_⟩⟩
    · intro e; change 1+log ((S t)^2)=log s+L t/a+R t/b at e
      have one : x=1 := by by_contra h; linarith only [log_lt_sub_one_of_pos px h,lg,ge,e]
      have sum : (S t)^2=s := by simpa using (div_eq_iff ps.ne').mp one
      have lg0 := lg; rw [one,log_one] at lg0
      have x1 : (S t)^2/s=1 := one
      have tie : (b*u-a*v)^2=0 := by
        have zero : (b*u-a*v)^2/(a*b*s)=0 := by linarith only [cost,e,lg0,x1]
        exact (div_eq_zero_iff.mp zero).resolve_right (mul_pos (mul_pos pa pb) ps).ne'
      have ratio := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp tie)
      rw [st] at sum; change (u+v)^2=a+b at sum; change a=u*(u+v) ∧ b=v*(u+v)
      constructor <;> apply mul_right_cancel₀ (add_pos pu pv).ne' <;>
        nlinarith only [ratio,congrArg (u*·) sum,congrArg (v*·) sum]
    · rintro ⟨ha,hb⟩; have ss : a+b=(S t)^2 := by
        rw [ha,hb,st]; change u*(u+v)+v*(u+v)=(u+v)^2; ring
      dsimp only [V,N]; rw [ss,ha,hb]; change _=log _+L t/(u*S t)+R t/(v*S t)
      rw [←uu,←vv]
      field_simp [pu.ne',pv.ne',pS.ne']; rw [st]; ring
  · intro l h lh empty left right z hz
    let b := (z-l)/(h-l); let a := 1-b; have pb : 0<b := div_pos (sub_pos.mpr hz.1) (sub_pos.mpr lh)
    have pa : 0<a := sub_pos.mpr ((div_lt_one (sub_pos.mpr lh)).mpr (by linarith only [hz.2]))
    have unit : a+b=1 := by dsimp only [a]; ring
    have mix : a*l+b*h=z := by dsimp only [a,b]; field_simp [(sub_pos.mpr lh).ne']; ring
    have cells i : max 0 (z-y i)=a*max 0 (l-y i)+b*max 0 (h-y i) ∧
        max 0 (y i-z)=a*max 0 (y i-l)+b*max 0 (y i-h) := by
      rcases empty i with low|hi
      · simp only [max_eq_right (sub_nonneg.mpr low),
          max_eq_right (sub_nonneg.mpr (low.trans hz.1.le)),
          max_eq_right (sub_nonneg.mpr (low.trans lh.le)),
          max_eq_left (sub_nonpos.mpr low),max_eq_left (sub_nonpos.mpr (low.trans hz.1.le)),
          max_eq_left (sub_nonpos.mpr (low.trans lh.le)),
          mul_zero,add_zero,and_true]
        linarith only [mix,congrArg (·*y i) unit]
      · simp only [max_eq_left (sub_nonpos.mpr (lh.le.trans hi)),
          max_eq_left (sub_nonpos.mpr (hz.2.le.trans hi)),
          max_eq_left (sub_nonpos.mpr hi),
          max_eq_right (sub_nonneg.mpr (lh.le.trans hi)),
          max_eq_right (sub_nonneg.mpr (hz.2.le.trans hi)),
          max_eq_right (sub_nonneg.mpr hi),
          mul_zero,add_zero,true_and]
        linarith only [mix,congrArg (·*y i) unit]
    have lmix : L z=a*L l+b*L h := by dsimp only [L]; simp_rw [(cells _).1,mul_add,sum_add_distrib,
      mul_left_comm (p _) a,mul_left_comm (p _) b,←mul_sum]
    have rmix : R z=a*R l+b*R h := by dsimp only [R]; simp_rw [(cells _).2,mul_add,sum_add_distrib,
      mul_left_comm (p _) a,mul_left_comm (p _) b,←mul_sum]
    obtain ⟨i,low⟩ := left; obtain ⟨j,hi⟩ := right
    have ll : L l<L h := by
      apply sum_lt_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (pp k).le)
      refine ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left ?_ (pp i)⟩
      rw [max_eq_right (sub_nonneg.mpr low.le),max_eq_right (sub_nonneg.mpr (low.trans lh).le)]
      linarith
    have strict := Real.strictConcaveOn_sqrt.2 (nnL l) (nnL h) ll.ne pa pb unit
    have weak := Real.strictConcaveOn_sqrt.concaveOn.2 (nnR l) (nnR h) pa.le pb.le unit
    simp only [smul_eq_mul] at strict weak
    have gt : a*S l+b*S h<S z := by dsimp only [S]; rw [lmix,rmix]; linarith only [strict,weak]
    have lowS : min (S l) (S h)<S z := by
      have f := mul_le_mul_of_nonneg_left (min_le_left (S l) (S h)) pa.le
      have g := mul_le_mul_of_nonneg_left (min_le_right (S l) (S h)) pb.le
      linarith only [f,g,gt,congrArg (·*min (S l) (S h)) unit]
    have positive (u : ℝ) (hu : u≤h) : 0<S u := by
      have r := single_le_sum (s := univ)
        (fun k _ => mul_nonneg (pp k).le (le_max_left 0 (y k-u))) (mem_univ j)
      have pn : 0<R u :=
        (mul_pos (pp j) (lt_max_of_lt_right (sub_pos.mpr (hu.trans_lt hi)))).trans_le r
      exact add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sqrt_pos.mpr pn)
    rcases le_total (S l) (S h) with le|ge
    · rw [min_eq_left le] at lowS; apply (min_le_left ..).trans_lt
      dsimp only [V]; apply add_lt_add_right
      exact log_lt_log (sq_pos_of_pos (positive l lh.le))
        ((sq_lt_sq₀ (positive l lh.le).le (positive z hz.2.le).le).mpr lowS)
    · rw [min_eq_right ge] at lowS; apply (min_le_right ..).trans_lt
      dsimp only [V]; apply add_lt_add_right
      exact log_lt_log (sq_pos_of_pos (positive h le_rfl))
        ((sq_lt_sq₀ (positive h le_rfl).le (positive z hz.2.le).le).mpr lowS)

end MathlibExt.Probability
