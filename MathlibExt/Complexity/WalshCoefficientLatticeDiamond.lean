/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Two Walsh correlations of a sign table fill a finite lattice inside a diamond.**
Take distinct characters $S,T$ on the uniform $n$-cube, with $N=2^n$ and $M=N/2$.
A pair $(a,b)$ occurs as their coefficients exactly when $N(a+b)=4k-2M$ and
$N(a-b)=4l-2M$ for integers $0\le k,l\le M$. Hence $|a|+|b|\le1$. The counts
can be chosen independently on the two halves where the characters agree or differ.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.5, p. 35, which asks for uniqueness of a coefficient of
magnitude above one half for sign functions and asks about real unit-norm scores. For two
prescribed distinct characters the entire attainable lattice of coefficient pairs is proved here
for sign tables; no analogous constraint on general real unit-norm scores is assumed. -/
theorem walsh_coefficient_lattice_diamond {n : ℕ} (S T : Finset (Fin n)) (st : S ≠ T) :
    let M : ℕ := 2^n/2
    ∀ a b : ℝ, ((∃ f : BoolCube n → ℝ, (∀ x,f x=1 ∨ f x= -1) ∧
      boolFourierCoeff n f S=a ∧ boolFourierCoeff n f T=b) ↔
      ∃ k≤M, ∃ l≤M, (2:ℝ)^n*(a+b)=4*k-2*M ∧ (2:ℝ)^n*(a-b)=4*l-2*M) ∧
      ((∃ f : BoolCube n → ℝ, (∀ x,f x=1 ∨ f x= -1) ∧
        boolFourierCoeff n f S=a ∧ boolFourierCoeff n f T=b) → |a|+|b|≤1) := by
  classical
  intro M a b
  let u := cubeChi n S; let v := cubeChi n T
  let P := univ.filter fun x => u x=v x
  have same x : x∈P ↔ u x=v x := by simp [P]
  have inv x : u x*v x=(if x∈P then 1 else -1) := by
    simp only [same]; rcases cubeChi_eq_one_or_neg_one S x with h|h <;>
      rcases cubeChi_eq_one_or_neg_one T x with t|t <;> norm_num [u,v,h,t]
  have bal := sum_cubeChi_mul_cubeChi_eq_ite (n := n) S T
  change ∑ x,u x*v x=_ at bal; rw [ite_eq_right st] at bal
  simp_rw [inv] at bal; rw [sum_ite] at bal
  have cmp : P.card+Pᶜ.card=2^n := by
    have h := card_le_univ P; rw [card_boolCube] at h; rw [card_compl,card_boolCube]; omega
  have eqCard : P.card=Pᶜ.card := by
    have neg : univ.filter (fun x => x∉P)=Pᶜ := by ext x; simp
    have balance : (P.card:ℝ) + -(Pᶜ.card:ℝ) = 0 := by simpa [neg] using bal
    exact_mod_cast (by linarith only [balance] : (P.card:ℝ)=Pᶜ.card)
  have pc : P.card=M := by dsimp [M]; omega
  have qc : Pᶜ.card=M := eqCard.symm.trans pc
  have nreal : (2:ℝ)^n=2*M := by exact_mod_cast (by omega : 2^n=2*M)
  let fK (K : Finset (BoolCube n)) x := u x*(if x∈K then 1 else -1)
  have val (K R : Finset (BoolCube n)) : (∑ x∈R,if x∈K then (1:ℝ) else -1)=2*(R∩K).card-R.card := by
    rw [sum_ite]; have eq : R.filter (fun x => x∈K)=R∩K := by ext x; simp
    have h := card_filter_add_card_filter_not (s := R) (fun x => x∈K); rw [eq] at h ⊢
    have er : ((R∩K).card:ℝ)+(R.filter (fun x => x∉K)).card=R.card := by exact_mod_cast h
    simp only [sum_const,nsmul_eq_mul,mul_one,mul_neg]; linarith only [er]
  have joint (K : Finset (BoolCube n)) :
      let c := boolFourierCoeff n (fK K) S; let d := boolFourierCoeff n (fK K) T
      (2:ℝ)^n*(c+d)=4*(P∩K).card-2*M ∧ (2:ℝ)^n*(c-d)=4*(Pᶜ∩K).card-2*M := by
    intro c d; let s x : ℝ := if x∈K then 1 else -1
    have cu : (2:ℝ)^n*c=∑ x,s x := by
      rw [show c=_ from boolFourierCoeff_eq_sum_div_two_pow ..,mul_div_cancel₀ _ (by positivity)]
      apply sum_congr rfl; intro x _; dsimp only [fK,s,u]
      rw [mul_right_comm,cubeChi_mul_self,one_mul]
    have cv : (2:ℝ)^n*d=∑ x,s x*(if x∈P then 1 else -1) := by
      rw [show d=_ from boolFourierCoeff_eq_sum_div_two_pow ..,mul_div_cancel₀ _ (by positivity)]
      apply sum_congr rfl; intro x _; dsimp only [fK,s]; rw [← inv]; ring
    have add x : s x+s x*(if x∈P then 1 else -1)=(if x∈P then 2*s x else 0) := by split_ifs <;> ring
    have sub x : s x-s x*(if x∈P then 1 else -1)=(if x∈Pᶜ then 2*s x else 0) := by
      by_cases hx : x∈P <;> simp [hx]; ring
    constructor
    · rw [mul_add,cu,cv,← sum_add_distrib]; simp_rw [add,Fintype.sum_ite_mem,← mul_sum]
      dsimp only [s]; rw [val,pc]; ring
    · rw [mul_sub,cu,cv,← sum_sub_distrib]; simp_rw [sub,Fintype.sum_ite_mem,← mul_sum]
      dsimp only [s]; rw [val,qc]; ring
  have iff : (∃ f : BoolCube n → ℝ, (∀ x,f x=1 ∨ f x= -1) ∧
      boolFourierCoeff n f S=a ∧ boolFourierCoeff n f T=b) ↔
      ∃ k≤M, ∃ l≤M,(2:ℝ)^n*(a+b)=4*k-2*M ∧ (2:ℝ)^n*(a-b)=4*l-2*M := by
    constructor
    · rintro ⟨f,h,rfl,rfl⟩; let K := univ.filter fun x => f x=u x
      have repr : f=fK K := by
        funext x; rcases h x with h|h <;> rcases cubeChi_eq_one_or_neg_one S x with z|z <;>
          norm_num [fK,K,u,h,z]
      refine ⟨(P∩K).card,(card_le_card inter_subset_left).trans pc.le,(Pᶜ∩K).card,
        (card_le_card inter_subset_left).trans qc.le,?_⟩
      simpa only [← repr] using joint K
    · rintro ⟨k,hk,l,hl,plus,minus⟩
      obtain ⟨U,hu,uk⟩ := exists_subset_card_eq (by rwa [pc] : k≤P.card)
      obtain ⟨V,hv,vl⟩ := exists_subset_card_eq (by rwa [qc] : l≤Pᶜ.card)
      have eu : P∩(U∪V)=U := by ext x; simp only [mem_inter,mem_union]; grind [mem_compl]
      have ev : Pᶜ∩(U∪V)=V := by ext x; simp only [mem_inter,mem_union]; grind [mem_compl]
      obtain ⟨e₁,e₂⟩ := joint (U∪V); rw [eu,uk] at e₁; rw [ev,vl] at e₂
      refine ⟨fK (U∪V),?_,?_,?_⟩
      · intro x; rcases cubeChi_eq_one_or_neg_one S x with z|z <;> dsimp [fK,u] <;>
          rw [z] <;> split_ifs <;> norm_num
      all_goals
        apply mul_left_cancel₀ (a := (2:ℝ)^n) (by positivity)
        linarith only [e₁,e₂,plus,minus]
  refine ⟨iff,?_⟩; intro h; obtain ⟨k,hk,l,hl,plus,minus⟩ := iff.mp h
  have kmax : (k:ℝ)≤M := by exact_mod_cast hk
  have lmax : (l:ℝ)≤M := by exact_mod_cast hl
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(2:ℝ)^n)).mp
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  all_goals first
    | rw [abs_of_nonneg ha,abs_of_nonneg hb]
    | rw [abs_of_nonneg ha,abs_of_nonpos hb]
    | rw [abs_of_nonpos ha,abs_of_nonneg hb]
    | rw [abs_of_nonpos ha,abs_of_nonpos hb]
  all_goals nlinarith only [plus,minus,kmax,lmax,nreal,Nat.cast_nonneg (α := ℝ) k,
    Nat.cast_nonneg (α := ℝ) l]

end BooleanCube
