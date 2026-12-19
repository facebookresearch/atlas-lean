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
open Finset
open scoped BigOperators

/-- **Two rectified moments distinguish censoring thresholds until one score survives.**
A finite population of real scores has positive weights. At a threshold retain each
positive excess and replace all other readings by zero. Divide its second raw moment
by the square of its first. This ratio is unchanged under any common positive scale.
For two ordered thresholds with a score above the higher one, the ratio increases
weakly. It increases strictly exactly when two distinct score levels exceed the lower
threshold. Thus two scaled first and second moments distinguish the thresholds before
saturation; once the threshold is known the nonzero first moment fixes the scale.
State weights need not be normalized and repeated scores are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces a finite full-support reference law
and its product spaces. The identification and saturation criteria for two rectified moments are
proved here. -/
theorem rectified_moment_inverse {I : Type*} [Fintype I] (w v : I → ℝ) (pw : ∀ i, 0 < w i)
    (t s : ℝ) (ts : t < s) (alive : ∃ i, s < v i) :
    let E := fun g : I → ℝ => ∑ i,w i*g i
    let X := fun u i => max (v i-u) 0
    let M := fun u => E (X u)
    let V := fun u => E (fun i => (X u i)^2)
    let R := fun u => V u/(M u)^2
    0<M s ∧ R t≤R s ∧ (R t<R s ↔ ∃ i j,t<v i ∧ v i<v j) ∧
      ∀ a b : ℝ,0<a → 0<b → a*M t=b*M s → a^2*V t=b^2*V s →
        (∀ i j,t<v i → t<v j → v i=v j) := by
  classical
  intro E X M V R
  obtain ⟨k,hk⟩ := alive
  have pos u (hu : u≤s) : 0<M u := sum_pos' (fun i _ => mul_nonneg (pw i).le (le_max_right ..))
    ⟨k,mem_univ _,mul_pos (pw _) (lt_max_of_lt_left (sub_pos.mpr (hu.trans_lt hk)))⟩
  have nt := pos t ts.le; have ns := pos s le_rfl
  let x := X t; let y := X s
  let A := M t; let B := M s
  let P := fun i => x i/A; let Q := fun i => y i/B
  have ep : E P=1 := by
    dsimp only [P,E,mul_div_assoc]; simp_rw [←mul_div_assoc,←sum_div]; exact div_self nt.ne'
  have eq : E Q=1 := by dsimp only [Q,E]; simp_rw [←mul_div_assoc,←sum_div]; exact div_self ns.ne'
  have an : A≠0 := nt.ne'; have bn : B≠0 := ns.ne'
  have ba : B<A := by
    have le i := max_le_max_right (0:ℝ) (show v i-s≤v i-t by linarith only [ts])
    apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le i) (pw i).le)
    refine ⟨k,mem_univ _,mul_lt_mul_of_pos_left ?_ (pw k)⟩
    rw [max_eq_left (sub_pos.mpr hk).le,max_eq_left (sub_pos.mpr (ts.trans hk)).le]; linarith
  let z := (s*A-t*B)/(A-B)
  have line : z*(A-B)=s*A-t*B := div_mul_cancel₀ _ (sub_pos.mpr ba).ne'
  have sz : s<z := by
    apply (lt_div_iff₀ (sub_pos.mpr ba)).mpr; nlinarith only [mul_pos (sub_pos.mpr ts) ns]
  let C := (z-t)/A+(z-s)/B
  have ratios i : (Q i-P i)*(Q i+P i-C)≥0 ∧
      ((Q i-P i)*(Q i+P i-C)=0 → P i=Q i) := by
    dsimp only [P,Q,x,y,X,C]
    by_cases h : v i≤t
    · simp [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans ts.le))]
    by_cases g : v i≤s
    · rw [max_eq_right (sub_nonpos.mpr g),max_eq_left (sub_pos.mpr (lt_of_not_ge h)).le]
      have l := div_pos (sub_pos.mpr (lt_of_not_ge h)) nt
      have less := div_lt_div_of_pos_right (sub_lt_sub_right (g.trans_lt sz) t) nt
      have more := div_pos (sub_pos.mpr sz) ns
      have strict : 0<(0/B-(v i-t)/A)*(0/B+(v i-t)/A-((z-t)/A+(z-s)/B)) :=
        mul_pos_of_neg_of_neg (by rw [zero_div]; linarith only [l])
          (by rw [zero_div]; linarith only [less,more])
      exact ⟨strict.le,fun e => (strict.ne' e).elim⟩
    rw [max_eq_left (sub_pos.mpr (lt_of_not_ge g)).le,max_eq_left (sub_pos.mpr (lt_of_not_ge h)).le]
    have diff : (v i-s)/B-(v i-t)/A=(v i-z)*(A-B)/(A*B) := by
      field_simp [an,bn]; nlinarith only [line]
    have plus : (v i-s)/B+(v i-t)/A-((z-t)/A+(z-s)/B)=(v i-z)*(A+B)/(A*B) := by
      field_simp [an,bn]; ring
    have form : ((v i-s)/B-(v i-t)/A)*((v i-s)/B+(v i-t)/A-((z-t)/A+(z-s)/B))=
        (v i-z)^2*((A-B)*(A+B)/(A*B)^2) := by rw [diff,plus]; ring
    have coef := div_pos (mul_pos (sub_pos.mpr ba) (add_pos nt ns)) (sq_pos_of_pos (mul_pos nt ns))
    rw [form]; refine ⟨mul_nonneg (sq_nonneg _) coef.le,fun e => ?_⟩
    have sq := (mul_eq_zero.mp e).resolve_right coef.ne'
    have zz := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp sq)
    apply Eq.symm; apply sub_eq_zero.mp; rw [diff,zz,sub_self,zero_mul,zero_div]
  have formula u : E (fun i => (X u i/M u)^2)=R u := by
    dsimp only [R,V,E]; simp_rw [div_pow,←mul_div_assoc,←sum_div]
  have id : E (fun i => (Q i-P i)*(Q i+P i-C))=R s-R t := by
    rw [←formula,←formula]; change _=E (fun i => (Q i)^2)-E (fun i => (P i)^2)
    have a : E (fun i => (Q i-P i)*(Q i+P i-C))=
        E (fun i => (Q i)^2)-E (fun i => (P i)^2)-C*(E Q-E P) := by
      dsimp only [E]
      rw [mul_sub,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [a,ep,eq]; ring
  have le : R t≤R s := by
    apply sub_nonneg.mp; rw [←id]; exact sum_nonneg (fun i _ => mul_nonneg (pw i).le (ratios i).1)
  have same (e : R t=R s) i : P i=Q i := by
    rw [e,sub_self] at id
    have nn i := mul_nonneg (pw i).le (ratios i).1
    have u := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp id i (mem_univ _)
    exact (ratios i).2 ((mul_eq_zero.mp u).resolve_left (pw i).ne')
  have one (e : R t=R s) i (hi : t<v i) : v i=z := by
    have Ppos : 0<P i := div_pos (lt_max_of_lt_left (sub_pos.mpr hi)) nt
    have Qpos : 0<Q i := (same e i) ▸ Ppos
    have si : s<v i := by by_contra! no; simp [Q,y,X,max_eq_right (sub_nonpos.mpr no)] at Qpos
    have u := same e i; dsimp only [P,Q,x,y,X] at u
    rw [max_eq_left (sub_pos.mpr hi).le,max_eq_left (sub_pos.mpr si).le] at u
    have h := (div_eq_div_iff nt.ne' ns.ne').mp u; apply (eq_div_iff (sub_pos.mpr ba).ne').mpr
    linarith only [h]
  refine ⟨ns,le,⟨?_,?_⟩,?_⟩
  · intro lt; by_contra! no
    have all i (hi : t<v i) : v i=v k := le_antisymm (no k i (ts.trans hk)) (no i k hi)
    have flat u (hu : t≤u) (uh : u≤s) i : X u i=if t<v i then v k-u else 0 := by
      dsimp only [X]; split_ifs with h; · rw [all i h,max_eq_left (sub_pos.mpr (uh.trans_lt hk)).le]
      exact max_eq_right (sub_nonpos.mpr ((le_of_not_gt h).trans hu))
    let W := ∑ i with t<v i,w i
    have val u (hu : t≤u) (uh : u≤s) : R u=1/W := by
      have m1 : M u=W*(v k-u) := by
        dsimp only [M,E,W]; simp_rw [flat u hu uh,mul_ite,mul_zero]; rw [←sum_filter,sum_mul]
      have m2 : V u=W*(v k-u)^2 := by
        dsimp only [V,E,W]
        simp_rw [flat u hu uh,ite_pow,zero_pow (by decide : 2≠0),mul_ite,mul_zero]
        rw [←sum_filter,sum_mul]
      have wpos : 0<W := sum_pos' (fun j _ => (pw j).le)
        ⟨k,mem_filter.mpr ⟨mem_univ _,ts.trans hk⟩,pw k⟩
      dsimp only [R]; rw [m1,m2]; field_simp [wpos.ne',(sub_pos.mpr (uh.trans_lt hk)).ne']
    linarith only [lt,val t le_rfl ts.le,val s ts.le le_rfl]
  · rintro ⟨i,j,hi,ij⟩
    exact le.lt_of_ne (fun e => ij.ne ((one e i hi).trans (one e j (hi.trans ij)).symm))
  · intro a b ap bp first second i j hi hj
    have e : R t=R s := by
      apply (div_eq_div_iff (sq_pos_of_pos nt).ne' (sq_pos_of_pos ns).ne').mpr
      have h := congrArg (fun z : ℝ => z^2) first
      apply mul_left_cancel₀ (pow_ne_zero 2 ap.ne'); nlinarith only [h,second,
        congrArg (fun z : ℝ => z*(M s)^2) second,congrArg (fun z : ℝ => z*(V s)) h]
    exact (one e i hi).trans (one e j hj).symm

end MathlibExt.Probability
