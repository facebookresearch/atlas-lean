/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Equiv
open scoped BigOperators

private theorem permutation_mean {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (f : A → ℝ) (x : A) : (𝔼 π : Perm A,f (π x)) = 𝔼 y,f y := by
  have same y : (𝔼 π : Perm A,f (π x)) = 𝔼 π : Perm A,f (π y) :=
    Fintype.expect_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ (fun π => by simp)
  have e : (𝔼 y,𝔼 π : Perm A,f (π y))=𝔼 y,f y := by
    rw [expect_comm]; have eq (π : Perm A) : (𝔼 y,f (π y))=𝔼 y,f y :=
      Fintype.expect_equiv π _ _ (fun y => rfl)
    simp_rw [eq]; simp
  rw [←e]; simp_rw [←same]; simp

/-- **Permuting a truth table gives equal variances on all nonconstant Walsh modes.**
Uniformly permute a fixed real table on a cube with $N>1$ vertices. The constant coefficient
stays equal to the table mean. Each nonconstant coefficient has mean zero, and the second
mixed moment for two nonconstant frequencies equals the original variance divided by $N-1$
when they coincide and zero otherwise. The output histogram is fixed in every draw.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.7, p. 35, asks for individual coefficient means and variances
under independent fair output signs. The full nonconstant covariance for a uniformly permuted
fixed real table, which preserves the output histogram rather than sampling independent signs,
is proved here. -/
theorem permuted_table_walsh_covariance {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ) :
    let N := (2:ℝ)^n
    let m := 𝔼 x,f x
    let V := 𝔼 x,(f x-m)^2
    let C := fun (π : Perm (BoolCube n)) => boolFourierCoeff n (fun x => f (π x))
    (∀ π,C π ∅=m) ∧ (∀ S : Finset (Fin n), S.Nonempty → (𝔼 π,C π S)=0) ∧
      ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty →
        (𝔼 π,C π S*C π T)=if S=T then V/(N-1) else 0 := by
  classical
  intro N m V C
  let A := BoolCube n; let g := fun x => f x-m
  have size : Fintype.card A=2^n := card_boolCube n
  have big : 1 < N := one_lt_pow₀ (by norm_num) hn.ne'
  have mean : (𝔼 x,g x)=0 := by
    dsimp only [g]; rw [expect_sub_distrib,Fintype.expect_const,sub_self]
  have gsum (π : Perm A) : (∑ y,g (π y))=0 := by
    rw [Equiv.sum_comp π]; rw [expect_eq_sum_div_two_pow,div_eq_zero_iff] at mean
    exact mean.resolve_right (by positivity)
  have cov (x y : A) : (𝔼 π : Perm A,g (π x)*g (π y))=if x=y then V else -V/(N-1) := by
    by_cases eq : x=y
    · subst y; simp only [ite_true,eq_self]
      simpa only [sq,g,V] using permutation_mean (fun z => g z*g z) x
    · rw [ite_eq_right eq]; let v := 𝔼 π : Perm A,g (π x)*g (π y)
      have same z (ne : z≠x) : (𝔼 π : Perm A,g (π x)*g (π z))=v := by
        apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap z y)); intro π
        simp [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ne.symm eq]
      have sum0 : (∑ z,𝔼 π : Perm A,g (π x)*g (π z))=0 := by
        simp_rw [←expect_sum_comm,←mul_sum,gsum,mul_zero]; simp
      have d : (𝔼 π : Perm A,g (π x)*g (π x))=V := by
        simpa [V,g,sq] using permutation_mean (fun z => g z*g z) x
      rw [←sum_erase_add _ _ (mem_univ x),d] at sum0
      rw [sum_congr rfl (fun z hz => same z (ne_of_mem_erase hz)),sum_const,nsmul_eq_mul] at sum0
      have count : ((univ.erase x).card:ℝ)=N-1 := by
        rw [card_erase_of_mem (mem_univ x),card_univ,size,
          Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)),Nat.cast_pow]; norm_num [N]
      rw [count] at sum0; apply (eq_div_iff (sub_ne_zero.mpr big.ne')).mpr; linarith only [sum0]
  have cg π S (ne : S.Nonempty) : C π S=𝔼 x,g (π x)*cubeChi n S x := by
    rw [←boolFourierCoeff_eq_expect]; change _=boolFourierCoeff n (fun x => f (π x)-m) S
    rw [boolFourierCoeff_sub,boolFourierCoeff_const,ite_eq_right ne.ne_empty,sub_zero]
  have chi S (ne : Finset.Nonempty S) : (𝔼 x,cubeChi n S x)=0 := by
    have h : (∑ x,cubeChi n S x)=0 := by
      simpa [ne.ne_empty] using sum_cubeChi_mul_cubeChi_eq_ite S ∅
    rw [expect_eq_sum_div_two_pow,h,zero_div]
  refine ⟨?_,?_,?_⟩
  · intro π; rw [show C π ∅=𝔼 x,f (π x) from (expect_eq_boolFourierCoeff_empty _).symm]
    exact Fintype.expect_equiv π _ _ fun x => rfl
  · intro S ne; simp_rw [cg _ S ne]; rw [expect_comm]
    simp_rw [←expect_mul,permutation_mean,mean,zero_mul]; simp
  · intro S T ns nt; simp_rw [cg _ S ns,cg _ T nt,Fintype.expect_mul_expect]; rw [expect_comm]
    have term x y : (𝔼 π : Perm A,g (π x)*cubeChi n S x*(g (π y)*cubeChi n T y))=
        (if x=y then V else -V/(N-1))*(cubeChi n S x*cubeChi n T y) := by
      have e (π : Perm A) : g (π x)*cubeChi n S x*(g (π y)*cubeChi n T y)=
          (g (π x)*g (π y))*(cubeChi n S x*cubeChi n T y) := by ring
      simp_rw [e,←expect_mul,cov]
    let b := -V/(N-1)
    have one x : (𝔼 y,(if x=y then V else b)*(cubeChi n S x*cubeChi n T y))=
        (V-b)*cubeChi n S x*cubeChi n T x/N := by
      have e y : (if x=y then V else b)*(cubeChi n S x*cubeChi n T y)=
          b*cubeChi n S x*cubeChi n T y+(if y=x then (V-b)*cubeChi n S x*cubeChi n T x else 0) := by
        by_cases h : y=x <;> simp [h,Ne.symm] <;> ring
      simp_rw [e,expect_add_distrib,←mul_expect,chi T nt,mul_zero,zero_add,
        expect_eq_sum_div_two_pow]
      simp [N]
    have swap x : (𝔼 π : Perm A,𝔼 y,g (π x)*cubeChi n S x*(g (π y)*cubeChi n T y))=
        (V-b)*cubeChi n S x*cubeChi n T x/N := by rw [expect_comm]; simp_rw [term]; exact one x
    rw [show (𝔼 x : A,𝔼 π : Perm A,𝔼 y,g (π x)*cubeChi n S x*(g (π y)*cubeChi n T y))=
        (𝔼 x,(V-b)*cubeChi n S x*cubeChi n T x/N) from expect_congr rfl fun x _ => swap x]
    rw [←expect_div,expect_eq_sum_div_two_pow]
    simp_rw [mul_assoc,←mul_sum,sum_cubeChi_mul_cubeChi_eq_ite]; split_ifs
    · change (V-b)*N/N/N=V/(N-1); dsimp only [b]
      field_simp [sub_ne_zero.mpr big.ne',(zero_lt_one.trans big).ne']; ring
    · ring

end BooleanCube
