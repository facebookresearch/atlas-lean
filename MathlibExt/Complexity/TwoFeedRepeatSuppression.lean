/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private theorem noBend (A B E F x y z : ℝ) (px : 0 < x) (xy : x < y) (yz : y < z)
    (live : 0 < A + B * x) (order : y * (A + B * y) < z * (A + B * z))
    (ex : x * (A + B * x) ^ 2 = E + F * x) (ey : y * (A + B * y) ^ 2 = E + F * y)
    (ez : z * (A + B * z) ^ 2 = E + F * z) : B = 0 := by
  have sec u v (lt : u<v) (a : u*(A+B*u)^2=E+F*u) (b : v*(A+B*v)^2=E+F*v) :
      A^2+2*A*B*(u+v)+B^2*(u^2+u*v+v^2)-F=0 := by
    have h : (v-u)*(A^2+2*A*B*(u+v)+B^2*(u^2+u*v+v^2)-F)=0 := by linear_combination b-a
    exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr lt).ne'
  have h : (z-x)*B*(2*A+B*(x+y+z))=0 := by
    linear_combination sec y z yz ey ez-sec x y xy ex ey
  by_contra ne
  have eq := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_pos.mpr (xy.trans yz)).ne' ne)
  have neg : B<0 := by
    by_contra! ge; nlinarith only [eq,live,mul_nonneg ge (show 0≤y+z-x by linarith)]
  have sign : A+B*(y+z)<0 := by
    nlinarith only [eq,mul_neg_of_neg_of_pos neg (show 0<y+z-x by linarith)]
  nlinarith only [order,mul_neg_of_pos_of_neg (sub_pos.mpr yz) sign]

/-- **Two uncalibrated repeat-suppression feeds recover a roster with three distinct masses.**
An iid stream of names is logged. Switching names always emits the new name; repeating
the previous name emits it with probability $1-s$. Before normalization the emission
rate of label $i$ is $R_s(p_i)=p_i(1-sp_i)$. Two feeds have different but unknown
suppression levels. Each reports only relative frequencies, so a rival may rescale
each entire readout separately. If the original law has three strictly ordered masses,
the only positive normalized rival is the original law and the two suppression levels
are determined as well. In contrast, for a four-label roster with one mass $a$ and three
equal masses $(1-a)/3$, every $9/20\le a\le1/2$ fits the very same two readouts at
different strictly interior suppression levels: the distinguished label shares are
$2/5$ and $5/12$, with the residual shared equally among the other three. Thus applying
two unknown filters is not equivalent to observing a fully specified jump chain. For
the algebraic uniqueness argument only the first suppression in each model needs an
upper bound of one; the second scale need only be nonzero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent label draws. The two-feed
calibration threshold and the two-level family of ambiguous rosters are proved here. -/
theorem two_feed_repeat_suppression :
    let R := fun s x : ℝ => x*(1-s*x)
    (∀ {I : Type} [Fintype I] (p q : I → ℝ),(∀ i,0<p i) → (∀ i,0<q i) →
      (∑ i,p i)=1 → (∑ i,q i)=1 → (∃ i j k,p i<p j ∧ p j<p k) →
      ∀ s t S T g h : ℝ,s≤1 → S≤1 → s≠t → 0<g → h≠0 →
      (∀ i,R s (p i)=g*R S (q i)) → (∀ i,R t (p i)=h*R T (q i)) →
      p=q ∧ s=S ∧ t=T ∧ g=1 ∧ h=1) ∧
      ∀ a∈Icc (9/20:ℝ) (1/2),let b := (1-a)/3; let share := fun s => R s a/(R s a+3*R s b)
        ∃ s∈Ioo (0:ℝ) 1,∃ t∈Ioo (0:ℝ) 1,s≠t ∧ share s=2/5 ∧ share t=5/12 := by
  classical
  intro R; constructor
  · intro I inst p q pp pq unit total three s t S T g h bs bS st pg ph obs1 obs2
    obtain ⟨i,j,k,xy,yz⟩ := three
    have ij : i≠j := fun eq => xy.ne (congrArg p eq)
    have jk : j≠k := fun eq => yz.ne (congrArg p eq)
    have ik : i≠k := fun eq => (xy.trans yz).ne (congrArg p eq)
    have pair (f : I → ℝ) (pos : ∀ u,0<f u) (mass : (∑ u,f u)=1) : f j+f k<1 := by
      have cap := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j,k}:Finset I))
        (fun a _ _ => (pos a).le)
      simp [ij,ik,jk,mass] at cap; linarith only [cap,pos i]
    have diff (x y s : ℝ) : R s y-R s x=(y-x)*(1-s*(x+y)) := by dsimp only [R]; ring
    have keep (f : I → ℝ) (pos : ∀ u,0<f u) (mass : (∑ u,f u)=1) v (le : v≤1) :
        0<1-v*(f j+f k) := by
      have a := pair f pos mass
      nlinarith only [a,mul_nonneg (sub_nonneg.mpr le) (add_pos (pos j) (pos k)).le]
    have qorder : q j<q k := by
      have e : R s (p k)-R s (p j)=g*(R S (q k)-R S (q j)) := by linear_combination obs1 k-obs1 j
      rw [diff,diff] at e; have pos := mul_pos (sub_pos.mpr yz) (keep p pp unit s bs)
      rw [e] at pos; have both := pos_of_mul_pos_right pos pg.le
      exact sub_pos.mp (pos_of_mul_pos_left both (keep q pq total S bS).le)
    have ident a b g (eq : ∀ u,p u*(1-a*p u)=g*(p u*(1-b*p u))) : a=b ∧ g=1 := by
      have trim u : 1-a*p u=g*(1-b*p u) := mul_left_cancel₀ (pp u).ne' (by nlinarith only [eq u])
      have v : (p j-p i)*(g*b-a)=0 := by linear_combination trim j-trim i
      have ratio := (mul_eq_zero.mp v).resolve_left (sub_pos.mpr xy).ne'
      have g1 : g=1 := by linear_combination -(trim i)+(p i)*ratio
      rw [g1] at ratio; exact ⟨by linarith only [ratio],g1⟩
    have distinct : S≠T := by
      rintro rfl; have rel u : p u*(1-s*p u)=(g/h)*(p u*(1-t*p u)) := by
        change R s (p u)=(g/h)*R t (p u); rw [obs1,obs2]; field_simp
      exact st (ident s t _ rel).1
    let X := fun i => R s (p i)/g; let Y := fun i => R t (p i)/h
    have a1 u : X u=q u-S*(q u)^2 := by
      dsimp only [X]; rw [obs1]; field_simp [pg.ne']; dsimp [R]; ring
    have a2 u : Y u=q u-T*(q u)^2 := by
      dsimp only [Y]; rw [obs2]; field_simp [ph]; dsimp [R]; ring
    let E := (1/g-1/h)/(T-S); let F := (t/h-s/g)/(T-S)
    let A := 1/g+S*E; let B := S*F-s/g
    have sq u : (q u)^2=p u*(E+F*p u) := by
      have eq : (T-S)*(q u)^2=X u-Y u := by rw [a1,a2]; ring
      dsimp only [E,F]; apply (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm distinct)))
      rw [eq]; dsimp only [X,Y,R]
      field_simp [pg.ne',ph,sub_ne_zero.mpr (Ne.symm distinct)]; ring
    have lin u : q u=p u*(A+B*p u) := by
      have eq := a1 u; rw [sq] at eq; dsimp only [X,R] at eq; dsimp only [A,B]
      linear_combination -eq
    have cubic u : p u*(A+B*p u)^2=E+F*p u := by
      apply mul_left_cancel₀ (pp u).ne'; have e := sq u; rw [lin] at e; nlinarith only [e]
    have z := noBend A B E F (p i) (p j) (p k) (pp i) xy yz
      (pos_of_mul_pos_right ((lin i) ▸ pq i) (pp i).le) (by simpa only [←lin] using qorder)
      (cubic _) (cubic _) (cubic _)
    have pure u : q u=p u*A := by rw [lin,z,zero_mul,add_zero]
    have scale := total; simp_rw [pure] at scale; rw [←sum_mul,unit,one_mul] at scale
    have eq : p=q := funext fun u => by rw [pure,scale,mul_one]
    subst q; obtain ⟨l,one⟩ := ident s S g obs1; obtain ⟨r,two⟩ := ident t T h obs2
    exact ⟨rfl,l,r,one,two⟩
  · intro a box b share; have pa := box.1; have ua := box.2
    let v := a^2+3*b^2
    have norm : a+3*b=1 := by dsimp only [b]; ring
    have pb : 0<b := by dsimp only [b]; linarith
    have pick (w : ℝ) (lo : 2/5≤w) (hi : w≤5/12) : ∃ s∈Ioo (0:ℝ) 1,share s=w := by
      have gap : a*(1-a)<w*(1-v) := by
        have pos : 0<1-v := by
          dsimp only [v,b]
          nlinarith only [pa,ua,mul_nonneg (show 0≤a by linarith) (sub_nonneg.mpr ua)]
        have h : a*(1-a)<2/5*(1-v) := by
          dsimp only [v,b]; nlinarith only [pa,ua,sq_nonneg (a-1/2)]
        exact h.trans_le (mul_le_mul_of_nonneg_right lo pos.le)
      have d : 0<a^2-w*v := by linarith only [gap,pa,hi]
      let s := (a-w)/(a^2-w*v)
      have sl : 0<s := div_pos (by linarith) d
      have su : s<1 := (div_lt_one d).mpr (by linarith only [gap])
      have eq : s*(a^2-w*v)=a-w := div_mul_cancel₀ _ d.ne'
      have va : 0<R s a := by
        dsimp only [R]; apply mul_pos (by linarith); nlinarith only [ua,sl,
          mul_nonneg (sub_nonneg.mpr su.le) (show 0≤a by linarith)]
      have vb : 0<R s b := by
        dsimp only [R]; apply mul_pos pb; nlinarith only [norm,pa,sl,
          mul_nonneg (sub_nonneg.mpr su.le) pb.le]
      refine ⟨s,⟨sl,su⟩,(div_eq_iff (show 0<R s a+3*R s b by linarith).ne').mpr ?_⟩
      dsimp only [R,v] at *; linear_combination -eq-w*norm
    obtain ⟨s,hs,x⟩ := pick (2/5) le_rfl (by norm_num)
    obtain ⟨t,ht,y⟩ := pick (5/12) (by norm_num) le_rfl
    exact ⟨s,hs,t,ht,fun e => by rw [e,y] at x; norm_num at x,x,y⟩

end MathlibExt.Probability
