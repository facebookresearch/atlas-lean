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

/-- **Two erased sites have an exact lower sampling bound on every nonempty Walsh band.**
Split the allowed parities into those that agree at the erased sites and those that differ.
If $M$ is the larger class size, the least possible retained sum of squared scores per unit
of squared coefficient norm is exactly $2^n-2M$. Equivalently, the sharp upper bound on
erased energy per unit of coefficient energy is $2M$. Both are attained, including when
nonzero band signals vanish on the retained sites. The lower bound is zero exactly when
the band contains every agreeing parity or every differing parity. The sites must be distinct.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.41(a), p. 90, discusses estimating low-degree coefficients
from a sample. The sharp conditioning floor after two site erasures is proved here. -/
theorem walsh_two_site_erasure_floor {n : ℕ} (B : Finset (Finset (Fin n))) (non : B.Nonempty)
    (x y : BoolCube n) (ne : x ≠ y) :
    let A := B.filter (fun S => cubeChi n S x=cubeChi n S y)
    let H := B.filter (fun S => cubeChi n S x≠cubeChi n S y)
    let M := (max A.card H.card:ℝ)
    let f := fun (c : Finset (Fin n) → ℝ) z => ∑ S∈B,c S*cubeChi n S z
    let E := fun (c : Finset (Fin n) → ℝ) => ∑ S∈B,(c S)^2
    let drop := fun c => (f c x)^2+(f c y)^2
    let keep := fun c => ∑ z∈(univ.erase x).erase y,(f c z)^2
    ((2:ℝ)^n=2*M ↔ (∀ S,cubeChi n S x=cubeChi n S y → S∈B) ∨
      (∀ S,cubeChi n S x≠cubeChi n S y → S∈B)) ∧
      (∀ c,drop c≤2*M*E c ∧ keep c≥(2^n-2*M)*E c) ∧
      ∃ c,0<E c ∧ drop c=2*M*E c ∧ keep c=(2^n-2*M)*E c := by
  classical
  intro A H M f E drop keep
  have partition (g : Finset (Fin n) → ℝ) : (∑ S∈B,g S)=(∑ S∈A,g S)+(∑ S∈H,g S) :=
    (sum_filter_add_sum_filter_not ..).symm
  have charSq S z : (cubeChi n S z)^2=1 := by rw [sq,cubeChi_mul_self]
  have opposite S (m : S∈H) : cubeChi n S y= -cubeChi n S x := by
    have d := (mem_filter.mp m).2
    have prod : (cubeChi n S y-cubeChi n S x)*(cubeChi n S y+cubeChi n S x)=0 := by
      linarith only [charSq S x,charSq S y]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp prod).resolve_left
      (sub_ne_zero.mpr (Ne.symm d)))
  let part := fun (C : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) => ∑ S∈C,c S*cubeChi n S x
  have dx c : drop c=2*((part A c)^2+(part H c)^2) := by
    have xs : f c x=part A c+part H c := partition _
    have ys : f c y=part A c-part H c := by
      have first : (∑ S∈A,c S*cubeChi n S y)=part A c := sum_congr rfl fun S h =>
        congrArg (c S * ·) (mem_filter.mp h).2.symm
      have last : (∑ S∈H,c S*cubeChi n S y)= -(part H c) := by
        dsimp only [part]; rw [←sum_neg_distrib]; apply sum_congr rfl
        intro S h; rw [opposite S h,mul_neg]
      dsimp only [f]; rw [partition,first,last]; ring
    dsimp only [drop]; rw [xs,ys]; ring
  have bound C c : (part C c)^2≤(C.card:ℝ)*∑ S∈C,(c S)^2 := by
    have cs := sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℝ)) (fun S => c S*cubeChi n S x)
    simpa [part,mul_pow,charSq] using cs
  have total c : (∑ z,(f c z)^2)=(2:ℝ)^n*E c := by
    have full z : f c z=∑ S,(if S∈B then c S else 0)*cubeChi n S z := by simp [f,ite_mul]
    have h := expect_sq_eq_sum_boolFourierCoeff_sq (f c); rw [expect_eq_sum_div_two_pow] at h
    have co S : boolFourierCoeff n (f c) S=(if S∈B then c S else 0) := by
      rw [funext full,boolFourierCoeff_sum_mul_cubeChi]
    simp_rw [co,ite_pow,zero_pow (by decide : 2≠0)] at h; simp only [sum_ite_mem,univ_inter] at h
    exact (div_eq_iff (by positivity : (2:ℝ)^n≠0)).mp h |>.trans (mul_comm ..)
  have both c : keep c+drop c=(2:ℝ)^n*E c := by
    have a := sum_erase_add (s := univ) (fun z => (f c z)^2) (mem_univ x)
    have b := sum_erase_add (s := univ.erase x) (fun z => (f c z)^2)
      (mem_erase.mpr ⟨ne.symm,mem_univ y⟩)
    rw [total] at a; dsimp only [drop,keep]; linarith only [a,b]
  have mx (C : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) (le : (C.card:ℝ)≤M) :
      (part C c)^2≤M*(∑ S∈C,(c S)^2) := (bound C c).trans
        (mul_le_mul_of_nonneg_right le (sum_nonneg fun _ _ => sq_nonneg _))
  have criterion : (2:ℝ)^n=2*M ↔ (∀ S,cubeChi n S x=cubeChi n S y → S∈B) ∨
      (∀ S,cubeChi n S x≠cubeChi n S y → S∈B) := by
    let U := univ.filter (fun S : Finset (Fin n) => cubeChi n S x=cubeChi n S y)
    let W := univ.filter (fun S : Finset (Fin n) => cubeChi n S x≠cubeChi n S y)
    have a : A⊆U := fun S h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have b : H⊆W := fun S h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have cell S : cubeChi n S x*cubeChi n S y=
        (if cubeChi n S x=cubeChi n S y then (1:ℝ) else 0)-
        (if cubeChi n S x≠cubeChi n S y then 1 else 0) := by
      by_cases e : cubeChi n S x=cubeChi n S y
      · simp [e]
      · have zero : (cubeChi n S x-cubeChi n S y)*(cubeChi n S x+cubeChi n S y)=0 := by
          linarith only [charSq S x,charSq S y]
        have h := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr e)
        rw [ite_eq_right e,ite_eq_left e]; linear_combination cubeChi n S x*h-charSq S x
    have equal := sum_cubeChi_apply_mul_cubeChi_apply_eq_ite x y
    rw [ite_eq_right ne] at equal; simp_rw [cell,sum_sub_distrib] at equal
    simp only [sum_boole] at equal; change (U.card:ℝ)-W.card=0 at equal
    have cardEq : U.card=W.card := by exact_mod_cast sub_eq_zero.mp equal
    have num : U.card+W.card=2^n := by
      dsimp only [U,W]; rw [card_filter_add_card_filter_not]; simp
    have mc : max A.card H.card≤U.card :=
      max_le (card_le_card a) ((card_le_card b).trans_eq cardEq.symm)
    have eqv : (2:ℝ)^n=2*M ↔ max A.card H.card=U.card := by
      dsimp only [M]; constructor
      · intro e; have nat : 2^n=2*max A.card H.card := by exact_mod_cast e
        omega
      · intro e; exact_mod_cast (show 2^n=2*max A.card H.card by omega)
    rw [eqv]; constructor
    · intro eq; rcases le_total A.card H.card with h|h
      · right; rw [max_eq_right h,cardEq] at eq
        have id := eq_of_subset_of_card_le b eq.ge
        exact fun S hs => (mem_filter.mp (show S∈H from id.symm ▸ mem_filter.mpr ⟨mem_univ _,hs⟩)).1
      · left; rw [max_eq_left h] at eq; have id := eq_of_subset_of_card_le a eq.ge
        exact fun S hs => (mem_filter.mp (show S∈A from id.symm ▸ mem_filter.mpr ⟨mem_univ _,hs⟩)).1
    · rintro (hc|hc)
      · have sub : U⊆A := fun S h => mem_filter.mpr ⟨hc S (mem_filter.mp h).2,(mem_filter.mp h).2⟩
        exact le_antisymm mc ((card_le_card sub).trans (le_max_left ..))
      · have sub : W⊆H := fun S h => mem_filter.mpr ⟨hc S (mem_filter.mp h).2,(mem_filter.mp h).2⟩
        exact le_antisymm mc (cardEq ▸ ((card_le_card sub).trans (le_max_right ..)))
  refine ⟨criterion,?_⟩
  constructor
  · intro c; have e := partition (fun S => (c S)^2); change E c=_ at e
    have h : drop c≤2*M*E c := by
      rw [dx,e,mul_add]
      linarith only [mx A c (by dsimp only [M]; exact_mod_cast le_max_left A.card H.card),
        mx H c (by dsimp only [M]; exact_mod_cast le_max_right A.card H.card)]
    exact ⟨h,by linarith only [both c,h]⟩
  · let C := if A.card≤H.card then H else A
    let c := fun S => if S∈C then cubeChi n S x else 0
    have sub : C⊆B := by dsimp only [C]; split <;> apply filter_subset
    have size : (C.card:ℝ)=M := by dsimp only [C,M]; split <;> rename_i h <;> simp [h,le_of_not_ge]
    have posM : 0<M := by
      obtain ⟨S,hS⟩ := non; by_cases e : cubeChi n S x=cubeChi n S y
      · have pA := card_pos.mpr (show A.Nonempty from ⟨S,mem_filter.mpr ⟨hS,e⟩⟩)
        dsimp only [M]; exact_mod_cast pA.trans_le (le_max_left A.card H.card)
      · have pH := card_pos.mpr (show H.Nonempty from ⟨S,mem_filter.mpr ⟨hS,e⟩⟩)
        dsimp only [M]; exact_mod_cast pH.trans_le (le_max_right A.card H.card)
    have ec : E c=M := by simp [E,c,ite_pow,charSq,sum_ite_mem,inter_eq_right.mpr sub,size]
    have fc : f c x=M := by simp [f,c,ite_mul,sum_ite_mem,inter_eq_right.mpr sub,size]
    have fy : (f c y)^2=M^2 := by
      by_cases h : A.card≤H.card
      · have e : f c y= -f c x := by
          dsimp only [f]; rw [←sum_neg_distrib]; apply sum_congr rfl; intro S _; by_cases hS : S∈C
          · rw [opposite S (by simpa [C,h] using hS),mul_neg]
          · simp [c,hS]
        rw [e,neg_sq,fc]
      · have e : f c y=f c x := by
          apply sum_congr rfl; intro S _; by_cases hS : S∈C
          · rw [←(mem_filter.mp (show S∈A by simpa [C,h] using hS)).2]
          · simp [c,hS]
        rw [e,fc]
    have lost : drop c=2*M*E c := by dsimp only [drop]; rw [fc,fy,ec]; ring
    exact ⟨c,ec ▸ posM,lost,by linarith only [both c,lost]⟩

end BooleanCube
