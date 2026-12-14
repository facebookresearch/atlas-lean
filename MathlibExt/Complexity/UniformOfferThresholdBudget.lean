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

private theorem cubePrice (x y : ℝ) (px : 0 ≤ x) (py : 0 ≤ y) :
    y^3+3*y^2*(x-y)≤x^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) (show 0≤x+2*y by linarith)]

/-- **One extra threshold closes the payoff gap between two quantized uniform offers.**
Two independent offers are uniform on the unit interval. The first is reported only by
its interval in a partition with $m=n+1$ rows. For each reported row, take the first
offer if the second lies below a chosen cutoff. The two constant decisions (cutoffs zero
and one) are free; other cutoffs must belong to a shared menu. Measure expected loss in
*offer value* relative to always keeping the larger offer, not just the chance of choosing
incorrectly. Conditional on first value $x$, integrating the loss over the second offer
gives $(x-s)^2/2$. Thus the sum $C$ below is twenty-four times the expected loss.
With at most $n$ interior cutoffs the sharp minimum of $C$ is $4/(2m-1)^2$, attained by
putting the first cutoff at zero, making the first row half as wide as every other row,
and using the other rows' midpoints. With $m$ interior cutoffs the minimum is $1/m^2$;
this is already best even with an unlimited menu. The result includes arbitrary unequal
row lengths and cutoffs that need not lie inside their assigned row. The unrestricted
lower bound does not use the ordering of the rows or their containment in $[0,1]$:
positive lengths summing to one suffice. The proof of the scarce-menu lower bound
does not use $0\le s_i\le1$ for the cutoffs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent draws underlying the
two offers. The sharp menu-size payoff gap and the asymmetric optimal layout are proved here. -/
theorem uniform_offer_threshold_budget (n : ℕ) :
    let m : ℝ := (n:ℝ)+1; let N := 2*m-1
    let ok := fun (L U : Fin (n+1) → ℝ) => (∀ i,0≤L i ∧ L i<U i ∧ U i≤1) ∧
      (∀ i j,i<j → U i≤L j) ∧ (∑ i,(U i-L i))=1
    let C := fun (L U s : Fin (n+1) → ℝ) => ∑ i,(U i-L i)*((U i-L i)^2+3*(2*s i-L i-U i)^2)
    let fit := fun (k : ℕ) (s : Fin (n+1) → ℝ) => ∃ h : Fin k → ℝ,
      ∀ i,s i=0 ∨ s i=1 ∨ ∃ j,s i=h j
    (IsLeast {z | ∃ L U s,ok L U ∧ fit n s ∧ (∀ i,s i∈Icc (0:ℝ) 1) ∧ C L U s=z} (4/N^2)) ∧
      (IsLeast {z | ∃ L U s,ok L U ∧ fit (n+1) s ∧ (∀ i,s i∈Icc (0:ℝ) 1) ∧ C L U s=z} (1/m^2)) ∧
      ∀ L U s,ok L U → 1/m^2≤C L U s := by
  classical
  intro m N ok C fit
  have pm : 0<m := by dsimp [m]; positivity
  have pN : 0<N := by dsimp only [N,m]; linarith only [Nat.cast_nonneg n (α:=ℝ)]
  have dim : (Fintype.card (Fin (n+1)):ℝ)=m := by simp [m]
  have affine (d : Fin (n+1) → ℝ) (total : (∑ i,d i)=1) (a b : ℝ) :
      (∑ i,(a*d i+b))=a+m*b := by rw [sum_add_distrib,←mul_sum,total,mul_one]; simp [m]
  have free (L U s : Fin (n+1) → ℝ) (legal : ok L U) : 1/m^2≤C L U s := by
    let d := fun i => U i-L i; let t := 1/m; have pt : 0<t := one_div_pos.mpr pm
    have bound i : 3*t^2*d i-2*t^3≤d i*((d i)^2+3*(2*s i-L i-U i)^2) := by
      have p : 0≤d i := (sub_pos.mpr (legal.1 i).2.1).le
      nlinarith only [cubePrice _ _ p pt.le,mul_nonneg p (sq_nonneg (2*s i-L i-U i))]
    have low := sum_le_sum (s:=univ) (fun i _ => bound i)
    have eq := affine d legal.2.2 (3*t^2) (-(2*t^3)); simp only [sub_eq_add_neg] at low
    have val : 3*t^2+m*(-(2*t^3))=1/m^2 := by dsimp only [t]; field_simp; ring
    simpa only [←sub_eq_add_neg,C,d] using (val ▸ (eq ▸ low))
  have limited (L U s : Fin (n+1) → ℝ) (legal : ok L U) (use : fit n s) : 4/N^2≤C L U s := by
    obtain ⟨h,menu⟩ := use
    have bad : ∃ j,s j≤L j ∨ U j≤s j := by
      by_contra! good; have assign i : ∃ j,s i=h j := by
        rcases menu i with z|z|x
        · linarith [(legal.1 i).1,(good i).1]
        · linarith [(legal.1 i).2.2,(good i).2]
        · exact x
      choose f spec using assign
      have inj : Function.Injective f := by
        intro i j eq; have same : s i=s j := by rw [spec i,spec j,eq]
        rcases lt_trichotomy i j with less|e|more
        · linarith [(good i).2,(good j).1,legal.2.1 _ _ less]
        · exact e
        · linarith [(good j).2,(good i).1,legal.2.1 _ _ more]
      have card := Fintype.card_le_of_injective f inj; simp at card
    obtain ⟨j,out⟩ := bad; let t := 1/N; have pt : 0<t := one_div_pos.mpr pN
    let d := fun i => U i-L i; let g := fun i => (2*s i-L i-U i)
    have non i : 0≤d i := (sub_pos.mpr (legal.1 i).2.1).le
    have gap : d j^2≤g j^2 := by
      rcases out with lo|hi
      · have v : 0≤-g j-d j := by dsimp [d,g]; linarith
        nlinarith only [mul_nonneg v (show 0≤-g j+d j by linarith [non j])]
      · have v : 0≤g j-d j := by dsimp [d,g]; linarith
        nlinarith only [mul_nonneg v (show 0≤g j+d j by linarith [non j])]
    have each i : (12*t^2*d i-16*t^3)+(if i=j then 8*t^3 else 0)≤d i*((d i)^2+3*g i^2) := by
      by_cases e : i=j
      · subst i; simp only [ite_true]; nlinarith only [cubePrice _ _ (non j) pt.le,
          mul_nonneg (non j) (sub_nonneg.mpr gap)]
      · simp only [e,ite_false,add_zero]
        nlinarith only [cubePrice _ _ (non i) (show 0≤2*t by positivity),
          mul_nonneg (non i) (sq_nonneg (g i))]
    have low := sum_le_sum (s:=univ) (fun i _ => each i)
    rw [sum_add_distrib] at low; simp only [sum_ite_eq',Finset.mem_univ,ite_true] at low
    have eq := affine d legal.2.2 (12*t^2) (-(16*t^3)); simp only [←sub_eq_add_neg] at eq
    rw [eq] at low; have val : 12*t^2+m*(-(16*t^3))+8*t^3=4/N^2 := by
      dsimp only [t]; field_simp [pN.ne']; dsimp only [N]; ring
    change 4/N^2≤∑ i,d i*((d i)^2+3*g i^2)
    linarith only [low,val]
  have full : ∃ L U s,ok L U ∧ fit (n+1) s ∧ (∀ i,s i∈Icc (0:ℝ) 1) ∧ C L U s=1/m^2 := by
    let L := fun i : Fin (n+1) => (i.val:ℝ)/m; let U := fun i : Fin (n+1) => (i.val+1:ℝ)/m
    let s := fun i => (L i+U i)/2
    have order := fun (i : Fin (n+1)) => (show (i.val:ℝ)+1≤m by dsimp [m]; exact_mod_cast i.isLt)
    have base i : 0≤L i ∧ L i<U i ∧ U i≤1 := by
      dsimp only [L,U]; exact ⟨div_nonneg (Nat.cast_nonneg _) pm.le,
        (div_lt_div_iff_of_pos_right pm).mpr (by linarith),(div_le_one pm).mpr (order i)⟩
    have diff i : U i-L i=1/m := by dsimp only [U,L]; ring
    refine ⟨L,U,s,⟨base,?_,?_⟩,⟨s,fun i => Or.inr (Or.inr ⟨i,rfl⟩)⟩,?_,?_⟩
    · intro i j lt; exact div_le_div_of_nonneg_right (by exact_mod_cast lt) pm.le
    · simp_rw [diff]; rw [sum_const,card_univ,nsmul_eq_mul,dim]; field_simp
    · intro i; dsimp only [s]; obtain ⟨lo,h,hi⟩ := base i; constructor <;> linarith
    · dsimp only [C]; simp_rw [diff,show ∀ i,2*s i-L i-U i=0 by intro i; dsimp [s]; ring]
      simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,dim]
      field_simp
  have few : ∃ L U s,ok L U ∧ fit n s ∧ (∀ i,s i∈Icc (0:ℝ) 1) ∧ C L U s=4/N^2 := by
    let s := fun i : Fin (n+1) => (2*i.val:ℝ)/N
    let L := fun i => if i=(0:Fin (n+1)) then 0 else s i-1/N
    let U := fun i => s i+1/N; have pt := one_div_pos.mpr pN
    have top i : U i≤1 := by
      dsimp only [U,s,N,m]; rw [←add_div,div_le_one (by dsimp only [N,m] at pN; exact pN)]
      have v : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      linarith
    have base i : 0≤L i ∧ L i<U i ∧ U i≤1 := by
      have non : 0≤s i := div_nonneg (by positivity) pN.le
      dsimp only [L,U]; split_ifs with e
      · exact ⟨le_rfl,by linarith,top i⟩
      · have v : (1 : ℝ) ≤ (i.val : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (fun z => e (Fin.ext z))
        have g : 1/N≤s i := div_le_div_of_nonneg_right (by linarith) pN.le
        exact ⟨by linarith,by linarith,top i⟩
    have s0 : s 0=0 := by simp [s]
    have d i : U i-L i=(if i=0 then 1/N else 2/N) := by
      dsimp only [U,L]; split_ifs with e
      · subst i; rw [s0]; ring
      · ring
    have r i : (U i-L i)*((U i-L i)^2+3*(2*s i-L i-U i)^2)=
        (if i=0 then 4/N^3 else 8/N^3) := by
      dsimp only [L,U]; split_ifs with e
      · subst i; rw [s0]; ring
      · ring
    have parts (a b : ℝ) : (∑ i : Fin (n+1),if i=0 then a else b)=a+n*b := by
      simp [Fin.sum_univ_succ]
    refine ⟨L,U,s,⟨base,?_,?_⟩,?_,?_,?_⟩
    · intro i j lt; have ne : j≠0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) lt)
      have z : (i.val:ℝ)+1≤j.val := by exact_mod_cast lt
      dsimp only [L,U]; rw [ite_eq_right ne]; dsimp only [s]; apply (le_sub_iff_add_le).mpr
      calc _=(2*(i.val:ℝ)+2)/N := by ring
           _≤_ := div_le_div_of_nonneg_right (by linarith) pN.le
    · simp_rw [d]; rw [parts]; field_simp [pN.ne']; dsimp only [N,m]; ring
    · refine ⟨fun j => s j.succ,?_⟩; intro i
      refine Fin.cases (Or.inl s0) (fun j => Or.inr (Or.inr ⟨j,rfl⟩)) i
    · intro i
      exact ⟨div_nonneg (by positivity) pN.le,by linarith [top i,show U i=s i+1/N from rfl]⟩
    · dsimp only [C]; simp_rw [r]; rw [parts]; field_simp [pN.ne']; dsimp only [N,m]; ring
  exact ⟨⟨few,fun _ ⟨L,U,s,legal,use,_,e⟩ => e ▸ limited L U s legal use⟩,
    ⟨full,fun _ ⟨L,U,s,legal,_,_,e⟩ => e ▸ free L U s legal⟩,free⟩

end MathlibExt.Probability
