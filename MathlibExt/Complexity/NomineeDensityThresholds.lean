/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.HoffmanCirculation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set MathlibExt.Combinatorics.Graph.ArcNetwork

/-- **Only density thresholds have to be tested when steering two independent nominees.**
Two nominees are drawn independently with the same positive label frequencies $p_i$.
After seeing their ordered labels a selector chooses one. Its probability of naming the
first must stay within $l/2$ of one half. To realize target frequencies $q_i$, form the
sets on which $q_i>s p_i$ as $s$ varies. On each such set with proposal mass $P$ the
target mass may exceed $P$ by at most $lP(1-P)$. These tests suffice, despite examining
only prefixes sorted by target-to-proposal ratio rather than all subsets. At a tied
ratio the entire tie class may be included or excluded together. In the formula $x_{ij}$
is the first-choice probability above its floor $(1-l)/2$. A repeated nominee wins
regardless of this probability. Algebraically the criterion holds for any nonnegative
$l$ and any targets of total one; for the stated lottery take $l\le1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent nominations. The
target-density prefix criterion for a bounded steering policy is proved here. -/
theorem nominee_density_thresholds {I : Type*} [Fintype I] (p q : I → ℝ)
    (pp : ∀ i, 0 < p i) (unit : (∑ i, p i) = 1) (target : (∑ i, q i) = 1) (l : ℝ) (pl : 0 ≤ l) :
    let P := fun S : Finset I => ∑ i∈S,p i
    let Q := fun S : Finset I => ∑ i∈S,q i
    let T := fun s : ℝ => univ.filter fun i => s*p i<q i
    (∃ x : I → I → ℝ,(∀ i j,x i j∈Set.Icc (0:ℝ) l) ∧
      ∀ i,q i=p i+∑ j,p i*p j*(x i j-x j i)) ↔
      ∀ s,Q (T s)-P (T s)≤l*P (T s)*(1-P (T s)) := by
  classical
  intro P Q T
  let cap := fun a : I × I => l*p a.1*p a.2
  let D := fun i => q i-p i
  let ok := fun f : I × I → ℝ => IsBoundedFlow Prod.snd Prod.fst (fun _ => 0) cap D f
  have cap0 a : 0≤cap a := mul_nonneg (mul_nonneg pl (pp _).le) (pp _).le
  have d0 : ∑ i,D i=0 := by simp only [D,sum_sub_distrib,target,unit,sub_self]
  have row (f : I × I → ℝ) i : (incidenceMatrix Prod.snd Prod.fst).mulVec f i=
      (∑ j,f (i,j))-(∑ j,f (j,i)) := by
    rw [incidence_mulVec]; simp only [sum_filter,Fintype.sum_prod_type]
    have first : (∑ x : I,∑ y : I,if x=i then f (x,y) else 0)=∑ y,f (i,y) := by
      rw [sum_comm]; simp
    simp only [sum_ite_eq']; rw [first]; simp
  have reach : (∃ f,ok f) ↔ ∀ S : Finset I,Q S-P S≤l*P S*(1-P S) := by
    rw [show (∃ f,ok f) ↔ _ from exists_boundedFlow_iff Prod.snd Prod.fst _ _ D cap0 d0]
    have cut (S : Finset I) : (∑ a∈enteringArcs Prod.snd Prod.fst S,cap a)=l*P S*(1-P S) := by
      have out : (∑ j∈Sᶜ,p j)=1-P S := by dsimp only [P]; linarith only [sum_add_sum_compl S p,unit]
      calc _=∑ i∈S,∑ j∈Sᶜ,l*p i*p j := by
             simp only [enteringArcs,sum_filter,Fintype.sum_prod_type,cap]
             simp_rw [show ∀ i j,(if j∉S ∧ i∈S then l*p i*p j else 0)=
               (if i∈S then if j∉S then l*p i*p j else 0 else 0) by intros; split_ifs <;> simp_all]
             simp only [sum_ite_irrel,sum_const_zero]
             rw [←sum_filter,show (univ.filter fun i => i∈S)=S by ext; simp]
             apply sum_congr rfl; intro i _
             simpa only [←sum_filter] using congrArg (fun S : Finset I => ∑ j∈S,l*p i*p j)
               (show (univ.filter fun j => j∉S)=Sᶜ by ext; simp)
           _=_ := by simp_rw [←mul_sum,out,mul_assoc]; rw [←mul_sum]; dsimp only [P]; rw [sum_mul]
    simp only [cut,sum_const_zero,sub_zero,D,sum_sub_distrib,P,Q]
  have menus : (∃ f,ok f) ↔ ∃ x : I → I → ℝ,(∀ i j,x i j∈Set.Icc (0:ℝ) l) ∧
      ∀ i,q i=p i+∑ j,p i*p j*(x i j-x j i) := by
    constructor
    · rintro ⟨f,lo,hi,diff⟩; let x := fun i j => f (i,j)/(p i*p j)
      have weight i j : p i*p j*x i j=f (i,j) := by
        dsimp only [x]; field_simp [(pp i).ne',(pp j).ne']
      refine ⟨x,fun i j => ⟨div_nonneg (lo _) (mul_pos (pp i) (pp j)).le,?_⟩,?_⟩
      · apply (div_le_iff₀ (mul_pos (pp _) (pp _))).mpr; have h := hi (i,j)
        dsimp only [cap] at h; linarith only [h]
      · intro i; have h := congrFun diff i; rw [row] at h
        have term j : p i*p j*(x i j-x j i)=f (i,j)-f (j,i) := by
          rw [mul_sub,weight,mul_comm (p i) (p j),weight]
        simp_rw [term]; rw [sum_sub_distrib]; dsimp only [D] at h; linarith only [h]
    · rintro ⟨x,h,read⟩; let f := fun a : I×I => p a.1*p a.2*x a.1 a.2
      refine ⟨f,fun a => mul_nonneg (mul_pos (pp _) (pp _)).le (h _ _).1,?_,?_⟩
      · intro a
        exact (mul_le_mul_of_nonneg_left (h _ _).2 (mul_pos (pp _) (pp _)).le).trans_eq
          (by dsimp [cap]; ring)
      · funext i; rw [row,←sum_sub_distrib]; have e := read i
        have term j : f (i,j)-f (j,i)=p i*p j*(x i j-x j i) := by dsimp only [f]; ring
        simp_rw [term]; dsimp only [D]; linarith only [e]
  rw [←menus,reach]; refine ⟨fun all s => all _,?_⟩; intro checks X
  let a := P X; let s := 1+l*(1-2*a); let Y := T s; let b := P Y
  let score := fun i => q i-s*p i
  have posPart S : (∑ i∈S,score i)≤∑ i∈Y,score i := by
    have bound : (∑ i∈S,score i)≤∑ i∈S,max (score i) 0 := sum_le_sum fun _ _ => le_max_left ..
    apply bound.trans; apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => le_max_right (score i) 0)); dsimp only [Y,T]; rw [sum_filter]
    apply sum_le_sum; intro i _; dsimp only [score]; split_ifs with high
    · rw [max_eq_left (sub_nonneg.mpr high.le)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt high))]
  have expand S : (∑ i∈S,score i)=Q S-s*P S := by simp only [score,Q,P,sum_sub_distrib,mul_sum]
  have take := posPart X; rw [expand,expand] at take
  have good := checks s; change Q Y-b≤l*b*(1-b) at good; change Q X-s*a≤Q Y-s*b at take
  change Q X-a≤l*a*(1-a); dsimp only [s] at take
  nlinarith only [take,good,mul_nonneg pl (sq_nonneg (a-b))]

end MathlibExt.Probability
