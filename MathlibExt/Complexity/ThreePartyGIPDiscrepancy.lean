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
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open BooleanCube

private lemma splitAvg {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by rw [← univ_product_univ,expect_product]
private lemma eliminate {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    (keep : I → Bool) (F : I → J → ℝ) :
    (𝔼 i, if keep i then (𝔼 j, F i j) else 0)^2 ≤
      𝔼 p : J × J, 𝔼 i, F i p.1 * F i p.2 := by
  let v i := if keep i then (𝔼 j, F i j) else 0
  have var := expect_nonneg (s := univ) (fun i _ => sq_nonneg (v i - (𝔼 a, v a)))
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const] at var
  calc (𝔼 i, v i)^2 ≤ 𝔼 i, v i^2 := by nlinarith
       _ ≤ 𝔼 i, (𝔼 j, F i j)^2 := expect_le_expect fun i _ => by
         dsimp [v]; split <;> simp [sq_nonneg]
       _ = _ := by
         rw [splitAvg]; conv_rhs => rw [expect_comm]; enter [2,j]; rw [expect_comm]
         simp only [sq,expect_mul, mul_expect]; rw [expect_comm]
private def sign3 (a b c : Bool) : ℝ := if a && b && c then -1 else 1
private def G {n} (x y z : BoolCube n) : ℝ := ∏ i, sign3 (x i) (y i) (z i)
private lemma factor {n} {A : Type*} [Fintype A] (f : Fin n → A → ℝ) :
    (𝔼 x : Fin n → A, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]

private lemma gip_moment {n : ℕ} :
    (𝔼 v : BoolCube n × BoolCube n, 𝔼 u : BoolCube n × BoolCube n, 𝔼 x,
      (G x v.1 u.1 * G x v.1 u.2) * (G x v.2 u.1 * G x v.2 u.2)) = (3/4:ℝ)^n := by
    simp_rw [splitAvg]; let g (a b c d e : Bool) :=
      (sign3 e a c * sign3 e a d) * (sign3 e b c * sign3 e b d)
    have local_avg : (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, g a b c d e) = (3/4:ℝ) := by
      simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
      norm_num [g,sign3]
    simp only [G, ← prod_mul_distrib]; change (𝔼 a : BoolCube n, 𝔼 b : BoolCube n, 𝔼 c : BoolCube n,
      𝔼 d : BoolCube n, 𝔼 e : BoolCube n, ∏ i, g (a i) (b i) (c i) (d i) (e i)) = _
    have e1 (a b c d : BoolCube n) : (𝔼 e : BoolCube n, ∏ i, g (a i) (b i) (c i) (d i) (e i)) =
        ∏ i, 𝔼 e, g (a i) (b i) (c i) (d i) e :=
      factor (fun i last => g (a i) (b i) (c i) (d i) last)
    have e2 (a b c : BoolCube n) : (𝔼 d : BoolCube n, ∏ i, 𝔼 e, g (a i) (b i) (c i) (d i) e) =
        ∏ i, 𝔼 d, 𝔼 e, g (a i) (b i) (c i) d e :=
      factor (fun i last => 𝔼 e, g (a i) (b i) (c i) last e)
    have e3 (a b : BoolCube n) : (𝔼 c : BoolCube n, ∏ i, 𝔼 d, 𝔼 e, g (a i) (b i) (c i) d e) =
        ∏ i, 𝔼 c, 𝔼 d, 𝔼 e, g (a i) (b i) c d e :=
      factor (fun i last => 𝔼 d, 𝔼 e, g (a i) (b i) last d e)
    have e4 (a : BoolCube n) : (𝔼 b : BoolCube n, ∏ i, 𝔼 c, 𝔼 d, 𝔼 e, g (a i) (b i) c d e) =
        ∏ i, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, g (a i) b c d e :=
      factor (fun i last => 𝔼 c, 𝔼 d, 𝔼 e, g (a i) last c d e)
    simp_rw [e1,e2,e3,e4]; rw [factor (fun (_ : Fin n) a => 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, g a b c d e)]
    rw [prod_const,card_univ,Fintype.card_fin,local_avg]

/-- **Cylinder discrepancy for three-party generalized inner product.** Take three independent
uniform $n$-bit strings. The generalized inner-product sign is negative exactly when an odd
number of positions are one in all three strings. A cylinder intersection is specified by
three Boolean predicates, each seeing only a pair of strings. Its discrepancy is the absolute
mean of the sign times the indicator that all predicates hold. The fourth power of this
discrepancy is at most $(3/4)^n$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 5, Lemma 5.7, pp. 66–67.
This is the three-party specialization, retaining the finite product in the proof. -/
theorem three_party_gip_discrepancy {n : ℕ} (A B C : BoolCube n → BoolCube n → Bool) :
    let phase := fun (x y z : BoolCube n) => ∏ i, if x i && y i && z i then (-1:ℝ) else 1
    let corr := 𝔼 x, 𝔼 y, 𝔼 z, if A x y && B x z && C y z then phase x y z else 0
    |corr|^4 ≤ (3/4:ℝ)^n := by
  intro phase corr
  let F (p : BoolCube n × BoolCube n) (z : BoolCube n) :=
    if B p.1 z && C p.2 z then G p.1 p.2 z else 0
  have eq : corr = 𝔼 p : BoolCube n × BoolCube n, if A p.1 p.2 then (𝔼 z, F p z) else 0 := by
    rw [splitAvg]; apply expect_congr rfl; intro x _; apply expect_congr rfl; intro y _
    by_cases a : A x y <;> simp [phase,G,sign3,F,a]
  let H (p : BoolCube n × BoolCube n) (x y : BoolCube n) :=
    if C y p.1 && C y p.2 then G x y p.1 * G x y p.2 else 0
  let K (p : (BoolCube n × BoolCube n) × BoolCube n) := B p.2 p.1.1 && B p.2 p.1.2
  let T := 𝔼 p, if K p then 𝔼 y, H p.1 p.2 y else 0
  have first : corr^2 ≤ T := by
    rw [eq]; apply (eliminate (fun p => A p.1 p.2) F).trans_eq; dsimp only [T]
    conv_rhs => rw [splitAvg]
    apply expect_congr rfl; intro p _; rw [splitAvg]; apply expect_congr rfl; intro x _
    have row (y) : F (x,y) p.1 * F (x,y) p.2 =
        if K (p,x) then H p x y else 0 := by
      dsimp only [K,H,F]; by_cases h : B x p.1 <;> by_cases h' : B x p.2 <;>
        by_cases c : C y p.1 <;> by_cases c' : C y p.2 <;> simp [h,h',c,c']
    simp_rw [row]; cases t : K (p,x) <;> simp
  have second := eliminate K (fun p y => H p.1 p.2 y)
  change T^2 ≤ _ at second
  have drop (u v : BoolCube n × BoolCube n) : (𝔼 x, H u x v.1 * H u x v.2) ≤
      𝔼 x, (G x v.1 u.1 * G x v.1 u.2) * (G x v.2 u.1 * G x v.2 u.2) := by
    let h (i : Fin n) (b : Bool) := (sign3 b (v.1 i) (u.1 i) * sign3 b (v.1 i) (u.2 i)) *
      (sign3 b (v.2 i) (u.1 i) * sign3 b (v.2 i) (u.2 i))
    have ev (x) : (G x v.1 u.1 * G x v.1 u.2) * (G x v.2 u.1 * G x v.2 u.2) = ∏ i, h i (x i) := by
      simp only [h,G,prod_mul_distrib]
    have hh : ∀ i, (𝔼 b, h i b) = if v.1 i ≠ v.2 i ∧ u.1 i ≠ u.2 i then 0 else 1 := by
      intro i; rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
      cases a : v.1 i <;> cases b : v.2 i <;> cases c : u.1 i <;> cases d : u.2 i <;>
        norm_num [h,sign3,a,b,c,d]
    have nn : 0 ≤ 𝔼 x, (G x v.1 u.1 * G x v.1 u.2) * (G x v.2 u.1 * G x v.2 u.2) := by
      simp_rw [ev]; rw [factor]; simp_rw [hh]; apply prod_nonneg; intro i _; split <;> norm_num
    by_cases a : C v.1 u.1 && C v.1 u.2 <;> by_cases b : C v.2 u.1 && C v.2 u.2 <;>
      simp only [H,a,b,Bool.false_eq_true,ite_true,ite_false,zero_mul,mul_zero,
        Fintype.expect_const,le_refl,nn]
  calc |corr|^4 = (corr^2)^2 := by rw [show 4=2*2 by decide,pow_mul,sq_abs]
       _ ≤ T^2 := pow_le_pow_left₀ (sq_nonneg _) first _
       _ ≤ _ := second
       _ ≤ _ := le_trans (expect_le_expect fun v _ => (le_of_eq (splitAvg _)).trans
         (expect_le_expect fun u _ => drop u v)) (gip_moment (n := n)).le

end MathlibExt.Computability.CommunicationComplexity
