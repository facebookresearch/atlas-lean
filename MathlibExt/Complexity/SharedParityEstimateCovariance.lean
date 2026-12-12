/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma centered_sum {D : Type*} [Fintype D] [Nonempty D] (a b : D → ℝ)
    (za : (𝔼 x, a x) = 0) (zb : (𝔼 x, b x) = 0) (m : ℕ) :
    (𝔼 s : Fin m → D, (∑ i, a (s i)) * ∑ i, b (s i)) = m * 𝔼 x, a x*b x := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => D)
    rw [Fintype.expect_equiv e.symm _ (fun p => (∑ i,a (e p i)) * ∑ i,b (e p i))
      (fun _ => by simp), ← univ_product_univ,expect_product]
    simp only [e,Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,add_mul,
      mul_add,expect_add_distrib,Fintype.expect_const, ← mul_expect, ← expect_mul,ih,za,zb,
      mul_zero,zero_mul,add_zero,zero_add]; push_cast; ring

/-- **Covariance of parity estimates made from the same labeled examples.**
For an arbitrary sign labeling of the $n$-bit cube, use one batch of $m>0$ independent
uniformly drawn inputs. Estimate each Fourier coefficient by averaging the label times
its coordinate parity on those inputs. For any coordinate sets $S,T$, the mean product
of the two estimation errors is $(\mathbf1_{S=T}-\hat f(S)\hat f(T))/m$. In particular,
sharing examples does not make distinct estimates independent in general.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 3.30, p. 80, analyzes estimation of a single parity coefficient.
Exercise 3.41(a), p. 90, asks for reuse of one sample in the learner of Theorem 3.29. The
joint covariance identity for estimates from that sample is proved here. -/
theorem shared_parity_estimate_covariance {n m : ℕ} (hm : 0 < m) (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (S T : Finset (Fin n)) :
    let est := fun (s : Fin m → BoolCube n) U => 𝔼 i, f (s i)*cubeChi n U (s i)
    (𝔼 s, (est s S - boolFourierCoeff n f S) * (est s T - boolFourierCoeff n f T)) =
      ((if S=T then 1 else 0) - boolFourierCoeff n f S * boolFourierCoeff n f T)/m := by
  classical
  intro est
  let c := boolFourierCoeff n f
  let y U x := f x*cubeChi n U x
  let z U x := y U x-c U
  have mean U : (𝔼 x,y U x) = c U := (boolFourierCoeff_eq_expect ..).symm
  have zero U : (𝔼 x,z U x)=0 := by simp [z,expect_sub_distrib,mean]
  have prod x : y S x*y T x = cubeChi n S x*cubeChi n T x := by
    rcases sign x with h|h <;> simp [y,h]
  have orth : (𝔼 x, y S x*y T x) = if S=T then 1 else 0 := by
    simp_rw [prod]; rw [Fintype.expect_eq_sum_div_card,sum_cubeChi_mul_cubeChi_eq_ite]
    by_cases eq : S=T <;> simp [eq,BoolCube]
  have prodZ : (𝔼 x, z S x*z T x) = (if S=T then 1 else 0) - c S*c T := by
    simp only [z,sub_mul,mul_sub,expect_sub_distrib,Fintype.expect_const, ← mul_expect,
      ← expect_mul,mean,orth]; ring
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have err s U : est s U - c U = (∑ i,z U (s i))/m := by
    simp [est,Fintype.expect_eq_sum_div_card,z,y,sum_sub_distrib]; field_simp
  change (𝔼 s, (est s S - c S)*(est s T - c T)) = _
  simp_rw [err,div_mul_div_comm,div_eq_mul_inv]
  rw [← expect_mul,centered_sum _ _ (zero S) (zero T),prodZ]
  change _ = ((if S=T then 1 else 0) - c S*c T)*_; field_simp

end BooleanCube
