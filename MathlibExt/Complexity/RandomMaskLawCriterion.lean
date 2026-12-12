/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **An inverse inclusion transform tests whether multipliers come from a random mask.**
For a random observed set $R$, the multiplier at label $S$ is $u(S)=\Pr[S\subseteq R]$.
The law exists exactly when $u(\varnothing)=1$ and the signed inverse inclusion sum at
each mask is nonnegative. These inverse sums are its unique masses; the coordinates of
the mask need not be independent.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.28, p. 88, asks for the expansion of the projection obtained
by averaging completions outside a block. The characterization and unique recovery of
probability mixtures of these projections from proposed spectral multipliers are proved here; no
independence between mask coordinates is assumed. -/
theorem random_mask_law_criterion {n : ℕ} (u : Finset (Fin n) → ℝ) :
    let Z := fun (p : Finset (Fin n) → ℝ) (S : Finset (Fin n)) => ∑ R with S⊆R,p R
    let I := fun (w : Finset (Fin n) → ℝ) (R : Finset (Fin n)) =>
      ∑ T with R⊆T,(-1:ℝ)^(T \ R).card*w T
    let fits := fun p => (∀ R,0 ≤ p R) ∧ (∑ R,p R)=1 ∧ Z p=u
    let proj := fun (R : Finset (Fin n)) (f : BoolCube n → ℝ) x =>
      ∑ S ∈ R.powerset,boolFourierCoeff n f S*cubeChi n S x
    (∀ p,I (Z p)=p) ∧ Z (I u)=u ∧ ((∃! p,fits p) ↔ u ∅=1 ∧ ∀ R,0 ≤ I u R) ∧
      ∀ (p : Finset (Fin n) → ℝ) f x, (∑ R,p R*proj R f x) =
        ∑ S,Z p S*boolFourierCoeff n f S*cubeChi n S x := by
  classical
  intro Z I fits proj
  let W := fun (A B : Finset (Fin n)) i => if i∈A ∧ i∉B then (0:ℝ) else 1
  let D := fun (A B : Finset (Fin n)) i => if i∈A ∧ i∉B then (0:ℝ) else if i∉A ∧ i∈B then -1 else 1
  have w A B : (∏ i,W A B i)=if A⊆B then 1 else 0 := by
    by_cases sub : A⊆B
    · rw [ite_eq_left sub]; apply prod_eq_one; intro i _
      exact ite_eq_right (fun h => h.2 (sub h.1))
    · obtain ⟨i,ha,hb⟩ := not_subset.mp sub
      rw [ite_eq_right sub,prod_eq_zero (mem_univ i) (by simp [W,ha,hb])]
  have d A B : (∏ i,D A B i)=if A⊆B then (-1:ℝ)^(B \ A).card else 0 := by
    by_cases sub : A⊆B
    · rw [ite_eq_left sub]; have e i : D A B i=if i∈B \ A then -1 else 1 := by
        by_cases l : i∈A
        · simp [D,l,sub l]
        · by_cases r : i∈B <;> simp [D,l,r]
      simp_rw [e]; rw [Fintype.prod_ite_mem]; simp
    · obtain ⟨i,ha,hb⟩ := not_subset.mp sub
      rw [ite_eq_right sub,prod_eq_zero (mem_univ i) (by simp [D,ha,hb])]
  let X := fun (K : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ) (p : Finset (Fin n) → ℝ) A =>
    ∑ B : Finset (Fin n),(∏ i,K A B i)*p B
  have z p : Z p=X W p := by
    funext A; dsimp only [Z,X]; simp_rw [w,ite_mul,one_mul,zero_mul,sum_filter]
  have inv p : I p=X D p := by funext A; dsimp only [I,X]; simp_rw [d,ite_mul,zero_mul,sum_filter]
  let bitZ := fun (a b : Bool) => if a && !b then (0:ℝ) else 1
  let bitI := fun (a b : Bool) => if a && !b then (0:ℝ) else if !a && b then -1 else 1
  have two (K L : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ) (k l : Bool → Bool → ℝ)
      (hK : ∀ A B i,K A B i=k (decide (i∈A)) (decide (i∈B)))
      (hL : ∀ A B i,L A B i=l (decide (i∈A)) (decide (i∈B)))
      (kl : ∀ a b,(∑ j,k a j*l j b)=if a=b then 1 else 0) p : X K (X L p)=p := by
    let E : BoolCube n ≃ Finset (Fin n) :=
      { toFun := fun x => univ.filter fun i => x i=true, invFun := fun A i => decide (i∈A)
        left_inv := fun x => by funext i; simp, right_inv := fun A => by ext i; simp }
    have kernel A B : (∑ T : Finset (Fin n),(∏ i,K A T i)*(∏ i,L T B i))=if A=B then 1 else 0 := by
      simp_rw [←prod_mul_distrib]; rw [←E.sum_comp]; simp_rw [hK,hL]
      simp only [E,Equiv.coe_fn_mk,mem_filter,mem_univ,true_and,Bool.decide_eq_true]
      rw [←Fintype.prod_sum (fun (i : Fin n) (b : Bool) => k (decide (i∈A)) b*l b (decide (i∈B)))]
      simp_rw [kl]; rw [prod_boole]; congr 1; apply propext; simp [Finset.ext_iff]
    funext A; dsimp only [X]; simp_rw [mul_sum,←mul_assoc]; rw [sum_comm]
    simp_rw [←sum_mul,kernel,ite_mul,one_mul,zero_mul]; simp
  have wz A B i : W A B i=bitZ (decide (i∈A)) (decide (i∈B)) := by
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp [W,bitZ,a,b]
  have di A B i : D A B i=bitI (decide (i∈A)) (decide (i∈B)) := by
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp [D,bitI,a,b]
  have left p : I (Z p)=p := by
    rw [inv,z]
    exact two D W bitI bitZ di wz (fun a b => by
      cases a <;> cases b <;> norm_num [bitI,bitZ,Fintype.sum_bool]) p
  have right : Z (I u)=u := by
    rw [z,inv]
    exact two W D bitZ bitI wz di (fun a b => by
      cases a <;> cases b <;> norm_num [bitI,bitZ,Fintype.sum_bool]) u
  refine ⟨left,right,⟨?_,?_⟩,?_⟩
  · rintro ⟨p,⟨pos,unit,eq⟩,_⟩; have val := left p; rw [eq] at val; rw [val]
    refine ⟨?_,pos⟩; rw [←eq]; simpa [Z] using unit
  · rintro ⟨unit,pos⟩; refine ⟨I u,⟨pos,?_,right⟩,?_⟩
    · have e := congrFun right ∅; simpa [Z,unit] using e
    · rintro p ⟨_,_,eq⟩; exact (left p).symm.trans (congrArg I eq)
  · intro p f x; dsimp only [proj,Z]; simp_rw [mul_sum]
    have row R : (∑ S ∈ R.powerset,p R*(boolFourierCoeff n f S*cubeChi n S x)) =
        ∑ S : Finset (Fin n),if S⊆R then p R*(boolFourierCoeff n f S*cubeChi n S x) else 0 := by
      classical
      simp only [←sum_filter]; congr 1; ext S; simp
    simp_rw [row]; rw [sum_comm]; apply sum_congr rfl; intro S _
    rw [←sum_filter,mul_assoc,sum_mul]

end BooleanCube
