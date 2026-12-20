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

/-- **Coordinate dropout adds an overlap-dependent quadratic penalty to squared Walsh loss.**
For a finite band of parities use any input distribution and an independent random mask of
coordinates. A visible feature is scaled by its inverse inclusion probability, assumed finite
and positive. The expected squared loss is the unmasked loss plus a quadratic penalty. Its
pair coefficient is the input character correlation times the joint-to-product inclusion
ratio minus the correlation. The penalty is diagonal for every coefficient vector exactly
when every off-diagonal coefficient vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.41(a), p. 90, asks the reader to show that a single batch of
random examples can be used to estimate every low-degree Fourier coefficient in the Low-Degree
Algorithm. The exact squared-loss regularizer when parity features share a random
coordinate mask, with a criterion for all off-diagonal terms to vanish under a given input law,
is proved here. -/
theorem walsh_dropout_penalty {n : ℕ} {I : Type*} [Fintype I]
    (label : I → Finset (Fin n)) (p : BoolCube n → ℝ) (q : Finset (Fin n) → ℝ)
    (norm : (∑ M, q M) = 1) (target : BoolCube n → ℝ) :
    let v := fun S : Finset (Fin n) => ∑ M,if S⊆M then q M else 0
    let b := fun i x => cubeChi n (label i) x
    let g := fun (c : I → ℝ) x => ∑ i,c i*b i x
    let G := fun (c : I → ℝ) M x => ∑ i,if label i⊆M then c i*b i x/v (label i) else 0
    let K := fun i j => (∑ x,p x*b i x*b j x)*(v (label i∪label j)/(v (label i)*v (label j))-1)
    let penalty := fun c : I → ℝ => ∑ i,∑ j,c i*c j*K i j
    (∀ i,0<v (label i)) →
      (∀ c,(∑ x,p x*(∑ M,q M*(G c M x-target x)^2))=(∑ x,p x*(g c x-target x)^2)+penalty c) ∧
      ((∀ c,penalty c=∑ i,c i^2*K i i) ↔ ∀ i j,i≠j → K i j=0) := by
  classical
  intro v b g G K penalty pos
  let W := fun i (M : Finset (Fin n)) => if label i⊆M then 1/v (label i) else 0
  have form c M x : G c M x=∑ i,W i M*(c i*b i x) := by
    dsimp only [G,W]; apply sum_congr rfl; intro i _; split_ifs <;> ring
  have mean i : (∑ M,q M*W i M)=1 := by
    dsimp only [W]; simp_rw [mul_ite,mul_zero]
    have cell M : (if label i⊆M then q M*(1/v (label i)) else 0)=
        (if label i⊆M then q M else 0)/v (label i) := by split_ifs <;> ring
    simp_rw [cell,←sum_div]; exact div_self (pos i).ne'
  let r := fun i j => v (label i∪label j)/(v (label i)*v (label j))
  have pair i j : (∑ M,q M*(W i M*W j M))=r i j := by
    dsimp only [r,v]; rw [sum_div]; apply sum_congr rfl; intro M _
    dsimp only [W]; simp only [union_subset_iff]
    by_cases li : label i⊆M <;> by_cases lj : label j⊆M <;> simp [li,lj,v]; ring
  have center i j : (∑ M,q M*((W i M-1)*(W j M-1)))=r i j-1 := by
    have cell M : q M*((W i M-1)*(W j M-1))=q M*(W i M*W j M)-q M*W i M-q M*W j M+q M := by ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,pair,mean,norm]; ring
  have dev c M x : G c M x-g c x=∑ i,(c i*b i x)*(W i M-1) := by
    rw [form]; dsimp only [g]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  have zero c x : (∑ M,q M*(G c M x-g c x))=0 := by
    simp_rw [dev,mul_sum]; rw [sum_comm]; apply sum_eq_zero; intro i _
    simp_rw [mul_left_comm (q _),←mul_sum,mul_sub,mul_one,sum_sub_distrib,mean,norm]; ring
  have second c x : (∑ M,q M*(G c M x-g c x)^2)=
      ∑ i,∑ j,(c i*b i x)*(c j*b j x)*(r i j-1) := by
    simp_rw [dev,sq,sum_mul_sum,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; apply sum_congr rfl; intro j _
    have term M : q M*((c i*b i x*(W i M-1))*(c j*b j x*(W j M-1)))=
        ((c i*b i x)*(c j*b j x))*(q M*((W i M-1)*(W j M-1))) := by ring
    simp_rw [term,←mul_sum,center]
  have risk c x : (∑ M,q M*(G c M x-target x)^2)=
      (g c x-target x)^2+∑ i,∑ j,(c i*b i x)*(c j*b j x)*(r i j-1) := by
    have id M : q M*(G c M x-target x)^2=q M*(g c x-target x)^2+
        2*(g c x-target x)*(q M*(G c M x-g c x))+q M*(G c M x-g c x)^2 := by ring
    simp_rw [id,sum_add_distrib,←sum_mul,←mul_sum,norm,zero,second]; ring
  have sym i j : K i j=K j i := by
    dsimp only [K]; rw [union_comm,mul_comm (v (label i))]; congr 2; funext x; ring
  refine ⟨?_,?_⟩
  · intro c; simp_rw [risk,mul_add,sum_add_distrib]; congr 1; dsimp only [penalty,K]
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; apply sum_congr rfl; intro j _
    simp_rw [sum_mul,mul_sum]; apply sum_congr rfl; intro x _; dsimp only [r]; ring
  · constructor
    · intro eq i j ne
      let c := fun k => (if k=i then (1:ℝ) else 0)+(if k=j then 1 else 0)
      have h := eq c; dsimp only [penalty,c] at h
      simp only [add_mul,mul_add,ite_mul,mul_ite,mul_zero,zero_mul,one_mul,mul_one,
        sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at h
      have sqr k : ((if k=i then (1:ℝ) else 0)+(if k=j then 1 else 0))^2=
          (if k=i then 1 else 0)+(if k=j then 1 else 0) := by
        by_cases e : k=i <;> by_cases e' : k=j <;> simp_all
      simp_rw [sqr,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq',
        mem_univ,ite_true] at h
      linarith only [h,sym i j]
    · intro off c; dsimp only [penalty]; apply sum_congr rfl; intro i _
      rw [sum_eq_single i]; · ring
      · intro j _ ne; rw [off i j ne.symm,mul_zero]
      · simp

end BooleanCube
