/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private lemma samples {I : Type*} [Fintype I] (m : ℕ) (g : I → ℝ) :
    (𝔼 z : Fin m → I, ∏ j, g (z j)) = (𝔼 x, g x)^m := by
  classical
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]
  congr 1; simpa using (Fintype.prod_sum (fun (_ : Fin m) (x : I) => g x)).symm

/-- **Perfect positive parity tests on one uniform batch have exact count moments.**
Sample $m$ independent uniform cube inputs and test $L$ distinct nonempty parities. Count
those equal to $+1$ on the entire batch as $X$. Write $p=2^{-m}$. Then $E X=Lp$ and
$E X^2=Lp+L(L-1)p^2$. The probability $P$ of a positive count satisfies $P\le Lp$ and
$(Lp)^2\le P E[X^2]$, including empty test families and zero-length batches.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.24, p. 166, which asks for a high-probability small-bias
bound on a uniform random multiset. For the one-sided extreme event that a nonconstant parity is
positive on the entire batch, the exact first two count moments and the resulting upper and
lower probability bounds are proved here. No general ε-bias guarantee is claimed. -/
theorem perfect_parity_batch_moments {n : ℕ} (m : ℕ) (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, S.Nonempty) :
    let X := fun z : Fin m → BoolCube n => (F.filter fun S => ∀ j, cubeChi n S (z j) = 1).card
    let p := (1/2 : ℝ)^m; let L := (F.card : ℝ); let u := L*p
    let v := u+L*(L-1)*p^2
    let P := 𝔼 z, if 0 < X z then (1 : ℝ) else 0
    (𝔼 z, (X z : ℝ)) = u ∧ (𝔼 z, (X z : ℝ)^2) = v ∧ P ≤ u ∧ u^2 ≤ P*v := by
  classical
  intro X p L u v P
  let b := fun S (x : BoolCube n) => if cubeChi n S x = 1 then (1:ℝ) else 0
  let a := fun S (z : Fin m → BoolCube n) => ∏ j, b S (z j)
  have single S x : b S x = (1+cubeChi n S x)/2 := by
    rcases cubeChi_eq_one_or_neg_one S x with h|h <;> norm_num [b,h]
  have avg S (hs : S ∈ F) : (𝔼 x, cubeChi n S x) = 0 := by
    rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite,ite_eq_right (hF S hs).ne_empty,zero_div]
  have first S (hs : S ∈ F) : (𝔼 z, a S z) = p := by
    dsimp only [a]; rw [samples]; congr 1
    simp_rw [single,div_eq_mul_inv,← expect_mul,expect_add_distrib,Fintype.expect_const,avg S hs]
    norm_num
  have cross S (hs : S ∈ F) T (ht : T ∈ F) : (𝔼 z, a S z*a T z) = if S=T then p else p^2 := by
    dsimp only [a]; simp_rw [← prod_mul_distrib]; rw [samples m (fun x => b S x * b T x)]
    by_cases eq : S=T
    · subst T; simp only [ite_true]
      have sqb x : b S x*b S x = b S x := by dsimp [b]; split <;> norm_num
      simp_rw [sqb]; simpa [a,samples] using first S hs
    · rw [ite_eq_right eq]; have zero : (𝔼 x,cubeChi n S x*cubeChi n T x)=0 := by
        rw [expect_eq_sum_div_two_pow,sum_cubeChi_mul_cubeChi_eq_ite,ite_eq_right eq,zero_div]
      have row x : b S x*b T x = (1+cubeChi n S x+cubeChi n T x+cubeChi n S x*cubeChi n T x)/4 := by
        simp_rw [single]; ring
      simp_rw [row,div_eq_mul_inv,← expect_mul,expect_add_distrib,Fintype.expect_const,
        avg S hs,avg T ht,zero]
      dsimp [p]; rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have count z : (X z : ℝ)= ∑ S ∈ F, a S z := by
    dsimp only [X,a,b]; rw [← sum_boole]; apply sum_congr rfl; intro S _
    by_cases h : ∀ j, cubeChi n S (z j)=1
    · simp [h]
    · obtain ⟨j,hj⟩ := not_forall.mp h; rw [ite_eq_right h]; symm
      apply prod_eq_zero (mem_univ j); simp [hj]
  have μ : (𝔼 z, (X z : ℝ)) = u := by
    simp_rw [count,expect_sum_comm]; rw [sum_congr rfl (fun S hs => first S hs)]; simp [u,L]
  have μ2 : (𝔼 z, (X z : ℝ)^2) = v := by
    simp_rw [count,sq,sum_mul_sum,expect_sum_comm]; have inner S (hs : S ∈ F) :
        (∑ T ∈ F, 𝔼 z, a S z*a T z) = p+(L-1)*p^2 := by
      rw [sum_congr rfl (fun T ht => cross S hs T ht),← sum_erase_add _ _ hs]; simp only [ite_true]
      have h T (ht : T ∈ F.erase S) : (if S=T then p else p^2) = p^2 :=
        ite_eq_right (ne_of_mem_erase ht).symm
      rw [sum_congr rfl h,sum_const,card_erase_of_mem hs,nsmul_eq_mul,
        Nat.cast_sub (card_pos.mpr ⟨S,hs⟩)]
      dsimp [L]; push_cast; ring
    rw [sum_congr rfl inner,sum_const,nsmul_eq_mul]; dsimp [u,v,L]; ring
  let D := fun z => if 0<X z then (1:ℝ) else 0
  have small z : D z ≤ X z := by
    dsimp [D]; split_ifs with h
    · exact_mod_cast h
    · positivity
  have hit z : (X z:ℝ)*D z = X z := by
    dsimp [D]; by_cases h : X z=0 <;> simp [h,Nat.pos_iff_ne_zero]
  have id z : D z^2=D z := by dsimp [D]; split <;> norm_num
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun z => (X z:ℝ)) D
  simp_rw [hit,id,μ,μ2] at cs
  exact ⟨μ,μ2,μ ▸ expect_le_expect (fun z _ => small z), by simpa [P,D,mul_comm] using cs⟩

end BooleanCube
