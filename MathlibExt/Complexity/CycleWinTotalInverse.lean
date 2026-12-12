/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Aggregate wins identify the directed comparison probabilities and cyclic strengths.**
On an $n$-cycle let $p_i$ be the chance that label $i$ beats its successor. Strengths
are positive with $p_i=w_i/(w_i+w_{i+1})$, cyclically. At their common vertex neighboring
edges give total expected wins $b_i=1-p_i+p_{i+1}$. Form prefix sums of $b_i-1$. They
must return to zero, and their maximum minus minimum must be strictly below one. These
conditions suffice: one shift of all prefix sums gives the unique directed edge rates,
and all compatible strengths are then a common positive multiple of one explicit vector.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
feasibility criterion and normalized strength inverse for aggregate pair comparisons around one
cycle is proved here. -/
theorem cycle_win_total_inverse (n : ℕ) (hn : 3 ≤ n) (b : ℕ → ℝ) :
    let d := fun k => ∑ i∈range k,(b i-1)
    let Y := fun t k => t+d k
    let W := fun t k => ∏ i∈range k,((1-Y t i)/Y t i)
    let ok := fun (w : ℕ → ℝ) => (∀ i≤n,0<w i) ∧ w n=w 0 ∧ ∀ i<n,
      let next := if i+1=n then 0 else i+1
      1-w i/(w i+w (i+1))+w next/(w next+w (next+1))=b i
    let c := range n; let ne : c.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
    let l := c.inf' ne d; let h := c.sup' ne d
    ((∃ w,ok w) ↔ d n=0 ∧ h-l<1) ∧ (d n=0 ∧ h-l<1 → ∃! t,
      (∀ i<n,Y t i∈Set.Ioo (0:ℝ) 1) ∧ (∏ i∈range n,Y t i)=(∏ i∈range n,(1-Y t i)) ∧
        ok (W t) ∧ ∀ w,ok w ↔ 0<w 0 ∧ ∀ i≤n,w i=w 0*W t i) := by
  classical
  intro d Y W ok c ne l h
  obtain ⟨a,ha,la⟩ := exists_min_image c d ne
  obtain ⟨z,hz,hzmax⟩ := exists_max_image c d ne
  have leq : l=d a := le_antisymm (inf'_le _ ha) (le_inf' _ _ la)
  have heq : h=d z := le_antisymm (sup'_le _ _ hzmax) (le_sup' _ hz)
  have lo i (hi : i<n) : l≤d i := inf'_le _ (mem_range.mpr hi)
  have up i (hi : i<n) : d i≤h := le_sup' _ (mem_range.mpr hi)
  let edge := fun (w : ℕ → ℝ) i => w i/(w i+w (i+1))
  have ep w (pos : ∀ i≤n,0<w i) i (hi : i<n) : edge w i∈Set.Ioo (0:ℝ) 1 := by
    have p := pos i hi.le; have q := pos (i+1) (by omega)
    exact ⟨div_pos p (add_pos p q),(div_lt_one (add_pos p q)).mpr (by linarith)⟩
  have pre w (fit : ok w) k (hk : k≤n) :
      edge w (if k=n then 0 else k)=Y (edge w 0) k := by
    induction k with
    | zero => simp [Y,d]
    | succ k ih =>
      have u : k<n := by omega
      have z := fit.2.2 k u; change 1-edge w k+edge w (if k+1=n then 0 else k+1)=_ at z
      have prev := ih u.le; rw [ite_eq_right u.ne] at prev
      dsimp only [Y,d] at prev ⊢; rw [sum_range_succ]; linarith only [prev,z]
  have profile w (fit : ok w) k (hk : k<n) : Y (edge w 0) k=edge w k := by
    simpa only [ite_eq_right hk.ne] using (pre _ fit k hk.le).symm
  have recover w (pos : ∀ i≤n,0<w i) t (p : ∀ i<n,Y t i=edge w i) k (hk : k≤n) :
      w k=w 0*W t k := by
    induction k with
    | zero => simp [W]
    | succ k ih =>
      have u : k<n := by omega
      have step : w (k+1)=w k*((1-Y t k)/Y t k) := by
        rw [p k u]; dsimp only [edge]
        field_simp [(pos k u.le).ne',(add_pos (pos k u.le) (pos _ hk)).ne']; ring
      rw [step,ih u.le]; dsimp only [W]; rw [prod_range_succ]; ring
  let A := fun t => ∏ i∈c,Y t i; let B := fun t => ∏ i∈c,(1-Y t i)
  have necessary w (fit : ok w) : d n=0 ∧ h-l<1 ∧ A (edge w 0)=B (edge w 0) := by
    have dn := pre w fit n le_rfl; simp only [ite_true,Y] at dn
    have small i (hi : i<n) : Y (edge w 0) i∈Set.Ioo (0:ℝ) 1 := profile _ fit i hi ▸ ep _ fit.1 i hi
    have aa := small a (mem_range.mp ha); have zz := small z (mem_range.mp hz)
    have e := recover w fit.1 _ (profile w fit) n le_rfl
    have w0 := fit.1 0 (by omega); rw [fit.2.1] at e
    have w1 : W (edge w 0) n=1 := mul_left_cancel₀ w0.ne' (by linarith only [e])
    dsimp only [W] at w1; rw [prod_div_distrib] at w1
    have pa : A (edge w 0)≠0 := (prod_pos (fun i hi => (small _ (mem_range.mp hi)).1)).ne'
    exact ⟨by linarith only [dn],by dsimp only [Y] at aa zz; linarith only [aa.1,zz.2,leq,heq],
      ((div_eq_one_iff_eq pa).mp w1).symm⟩
  have sufficient (data : d n=0 ∧ h-l<1) : ∃! t,(∀ i<n,Y t i∈Set.Ioo (0:ℝ) 1) ∧ A t=B t ∧
      ok (W t) ∧ ∀ w,ok w ↔ 0<w 0 ∧ ∀ i≤n,w i=w 0*W t i := by
    let L := -l; let H := 1-h; have lh : L<H := by dsimp only [L,H]; linarith only [data.2]
    have box t (v : t∈Set.Ioo L H) i (hi : i<n) : Y t i∈Set.Ioo (0:ℝ) 1 := by
      obtain ⟨x,y⟩ := v; dsimp only [L,H,Y] at *
      constructor <;> linarith only [x,y,lo i hi,up i hi]
    have last t (v : ∀ i<n,Y t i∈Set.Ioo (0:ℝ) 1) : t∈Set.Ioo L H := by
      have m := v a (mem_range.mp ha); have M := v z (mem_range.mp hz); dsimp only [L,H,Y] at *
      exact ⟨by linarith only [m.1,leq],by linarith only [M.2,heq]⟩
    have al : A L=0 := prod_eq_zero ha (by dsimp only [Y,L]; rw [leq]; ring)
    have bh : B H=0 := prod_eq_zero hz (by dsimp only [Y,H]; rw [heq]; ring)
    have ah : 0<A H := prod_pos (fun i hi => by
      dsimp only [H,Y]; linarith only [lo i (mem_range.mp hi),data.2])
    have bl : 0<B L := prod_pos (fun i hi => by
      dsimp only [L,Y]; linarith only [up i (mem_range.mp hi),data.2])
    let f := fun t => A t-B t
    obtain ⟨t,ht,zero⟩ := intermediate_value_Icc lh.le (f := f) (by dsimp only [f,A,B,Y]; fun_prop)
      (show (0:ℝ)∈Set.Icc (f L) (f H) from ⟨by dsimp only [f]; rw [al]; linarith,
        by dsimp only [f]; rw [bh]; linarith⟩)
    have eq : A t=B t := sub_eq_zero.mp zero
    have it : t∈Set.Ioo L H := ⟨ht.1.lt_of_ne (by rintro rfl; linarith only [al,eq,bl]),
      ht.2.lt_of_ne (by rintro rfl; linarith only [eq,bh,ah])⟩
    have bp := box t it
    have mono : StrictMonoOn f (Set.Ioo L H) := by
      intro x hx y hy xy; dsimp only [f]; apply sub_lt_sub
      · apply prod_lt_prod_of_nonempty₀ (fun i hi => (box x hx i (mem_range.mp hi)).1) _ ne
        intro i _; dsimp only [Y]; linarith only [xy]
      · apply prod_lt_prod_of_nonempty₀
          (fun i hi => sub_pos.mpr (box y hy i (mem_range.mp hi)).2) _ ne
        intro i _; dsimp only [Y]; linarith only [xy]
    have unique u (v : ∀ i<n,Y u i∈Set.Ioo (0:ℝ) 1) (e : A u=B u) : u=t :=
      mono.injOn (last _ v) it ((sub_eq_zero.mpr e).trans zero.symm)
    have pW k (hk : k≤n) : 0<W t k := prod_pos (fun i hi => div_pos
      (sub_pos.mpr (bp i ((mem_range.mp hi).trans_le hk)).2)
      (bp i ((mem_range.mp hi).trans_le hk)).1)
    have wzero : W t 0=1 := by simp [W]
    have wn : W t n=1 := by
      dsimp only [W]; rw [prod_div_distrib]
      have nz : A t≠0 := (prod_pos (fun i hi => (bp i (mem_range.mp hi)).1)).ne'
      exact (div_eq_one_iff_eq nz).mpr eq.symm
    have given w (pw : 0<w 0) (val : ∀ k≤n,w k=w 0*W t k) : ok w := by
      have ed k (hk : k<n) : edge w k=Y t k := by
        have v := val k hk.le; have q := val (k+1) (by omega); dsimp only [W] at q
        rw [prod_range_succ] at q; change w (k+1)=w 0*(W t k*((1-Y t k)/Y t k)) at q
        apply (div_eq_iff (add_pos (v ▸ mul_pos pw (pW k hk.le))
          (val (k+1) (by omega) ▸ mul_pos pw (pW (k+1) (by omega)))).ne').mpr
        rw [v,q]; field_simp [(bp k hk).1.ne']; ring
      refine ⟨fun k hk => val k hk ▸ mul_pos pw (pW k hk),by rw [val n le_rfl,wn,mul_one],
        fun k hk => ?_⟩
      change 1-edge w k+edge w (if k+1=n then 0 else k+1)=_
      rw [ed k hk]; split_ifs with e
      · rw [ed 0 (by omega)]; have q := data.1; rw [←e] at q; dsimp only [d] at q
        rw [sum_range_succ] at q; dsimp only [Y,d]; rw [sum_range_zero]; linarith only [q]
      · rw [ed _ (by omega)]; dsimp only [Y,d]; rw [sum_range_succ]; ring
    refine ⟨t,⟨bp,eq,given _ (pW 0 (by omega)) (fun k _ => by rw [wzero,one_mul]),fun w => ⟨?_,?_⟩⟩,
      fun u hu => unique _ hu.1 hu.2.1⟩
    · intro fit
      have u := unique _ (fun i hi => profile _ fit i hi ▸ ep _ fit.1 i hi) (necessary w fit).2.2
      exact ⟨fit.1 0 (by omega),fun i hi => u ▸ recover w fit.1 _ (profile w fit) i hi⟩
    · rintro ⟨p,eq⟩; exact given w p eq
  exact ⟨⟨fun ⟨w,h⟩ => ⟨(necessary w h).1,(necessary w h).2.1⟩,fun h => by
    obtain ⟨t,ht,_⟩ := sufficient h; exact ⟨W t,ht.2.2.1⟩⟩,sufficient⟩

end MathlibExt.Probability
