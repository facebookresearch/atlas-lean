/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def bit (r : Option Bool) (b : Bool) := r.getD b
private noncomputable def wt (δ : ℝ) : Option Bool → ℝ
  | none => δ
  | some _ => (1-δ)/2
private noncomputable def term (s u : Bool) (r : Option Bool) : ℝ :=
  𝔼 b : Bool, (if u then cubeVal (bit r b) else 1) * (if s then cubeVal b else 1)
private lemma factor {n} (g : Fin n → Bool → ℝ) :
    (𝔼 x : BoolCube n, ∏ i, g i (x i)) = ∏ i, 𝔼 b, g i b := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,BoolCube,Fintype.card_fun,Nat.cast_pow, ← Fintype.prod_sum]
private lemma first (δ : ℝ) (s u : Bool) : (∑ r, wt δ r * term s u r) =
    if s = u then (if s then δ else 1) else 0 := by
  simp only [Fintype.sum_option,Fintype.sum_bool,term,Fintype.expect_eq_sum_div_card]
  cases s <;> cases u <;> norm_num [wt,bit,cubeVal]
private lemma second (δ : ℝ) (s u v : Bool) : (∑ r, wt δ r * (term s u r * term s v r)) =
    if u = v then (if s then (if u then δ else 0) else if u then 1-δ else 1) else 0 := by
  simp only [Fintype.sum_option,Fintype.sum_bool,term,Fintype.expect_eq_sum_div_card]
  cases s <;> cases u <;> cases v <;> norm_num [wt,bit,cubeVal]

/-- **First two moments of a randomly restricted Fourier coefficient.** Let $f$ give real
values on $n$ input signs. Independently at each position, leave the input free with
probability $\delta\in[0,1]$, otherwise fix it to either sign with equal probability.
Regard the restricted function as a table on all $n$ bits, ignoring the fixed positions.
For a frequency $S$ its mean coefficient is $\delta^{|S|}\widehat f(S)$. Its mean squared
coefficient is the sum of $\delta^{|S|}(1-\delta)^{|U\setminus S|}\widehat f(U)^2$ over
supersets $U$ of $S$. A Fourier coefficient is the uniform mean of the table multiplied
by the product of signs at the frequency's positions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.3, Proposition 4.17, pp. 98–99. -/
theorem random_restriction_moments {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n))
    (δ : Set.Icc (0 : ℝ) 1) :
    let w := fun (r : Fin n → Option Bool) => ∏ i, (r i).elim δ.val (fun _ => (1-δ.val)/2)
    let a := fun r => boolFourierCoeff n (fun x => f (fun i => (r i).getD (x i))) S
    (∑ r, w r*a r) = δ.val^S.card * boolFourierCoeff n f S ∧
      (∑ r, w r*(a r)^2) = ∑ U : Finset (Fin n) with S ⊆ U,
        δ.val^S.card * (1-δ.val)^(U \ S).card * boolFourierCoeff n f U ^2 := by
  classical
  intro w a; let c := boolFourierCoeff n f
  let h (U : Finset (Fin n)) (r : Fin n → Option Bool) :=
    ∏ i, term (decide (i∈S)) (decide (i∈U)) (r i)
  have mon U r :
      boolFourierCoeff n (fun x => cubeChi n U (fun i => (r i).getD (x i))) S = h U r := by
    rw [boolFourierCoeff_eq_expect]; unfold h term; rw [← factor]; apply expect_congr rfl
    intro x _; simp only [prod_mul_distrib,decide_eq_true_eq, prod_ite_mem_eq, cubeChi,bit]
  have rep r : a r = ∑ U, c U * h U r := by
    dsimp only [a]; rw [boolFourierCoeff_eq_expect]
    have ex (x : BoolCube n) : f (fun i => (r i).getD (x i)) =
        ∑ U, c U * cubeChi n U (fun i => (r i).getD (x i)) :=
      (sum_boolFourierCoeff_mul_cubeChi f _).symm
    simp_rw [ex,sum_mul,mul_assoc,expect_sum_comm, ← mul_expect, ← boolFourierCoeff_eq_expect,mon]
  have rwW r : w r = ∏ i, wt δ.val (r i) := by apply prod_congr rfl; intro i _; cases r i <;> rfl
  have lin U : (∑ r, w r*h U r) = if U=S then δ.val^S.card else 0 := by
    let G (i : Fin n) (b : Option Bool) := wt δ.val b * term (decide (i∈S)) (decide (i∈U)) b
    simp only [rwW,h, ← prod_mul_distrib]; rw [← Fintype.prod_sum G]; simp only [G,first]
    by_cases eq : U=S
    · subst U; simp
    · obtain ⟨i,hi⟩ : ∃ i, ¬(i∈S ↔ i∈U) := by
        by_contra! e; exact eq (Finset.ext fun i => (e i).symm)
      rw [ite_eq_right eq]; apply prod_eq_zero (mem_univ i)
      by_cases s : i∈S <;> by_cases u : i∈U <;> simp_all
  have gram U V : (∑ r, w r*(h U r*h V r)) =
      if U=V ∧ S ⊆ U then δ.val^S.card*(1-δ.val)^(U \ S).card else 0 := by
    let G (i : Fin n) (b : Option Bool) := wt δ.val b *
      (term (decide (i∈S)) (decide (i∈U)) b * term (decide (i∈S)) (decide (i∈V)) b)
    simp only [rwW,h, ← prod_mul_distrib]; rw [← Fintype.prod_sum G]; simp only [G,second]
    by_cases eq : U=V
    · subst V; by_cases sub : S ⊆ U
      · simp only [true_and,sub,ite_true]; have point i :
            (if decide (i∈S) then (if decide (i∈U) then δ.val else 0)
             else if decide (i∈U) then 1-δ.val else 1) =
            (if i∈S then δ.val else 1) * (if i∈U \ S then 1-δ.val else 1) := by
          by_cases s : i∈S
          · simp [s,sub s]
          · by_cases u : i∈U <;> simp [s,u]
        simp_rw [point]; rw [prod_mul_distrib,prod_ite_mem_eq,prod_ite_mem_eq,prod_const,prod_const]
      · simp only [true_and,sub,ite_false,ite_true]; obtain ⟨i,hs,hu⟩ := not_subset.mp sub
        apply prod_eq_zero (mem_univ i); simp [hs,hu]
    · simp only [eq,false_and,ite_false]; obtain ⟨i,hi⟩ : ∃ i, ¬(i∈U ↔ i∈V) := by
        by_contra! e; exact eq (Finset.ext e)
      apply prod_eq_zero (mem_univ i); by_cases u : i∈U <;> by_cases v : i∈V <;> simp_all
  constructor
  · simp_rw [rep,mul_sum]; rw [sum_comm]; simp_rw [mul_left_comm (w _) (c _), ← mul_sum,lin]
    simp [c,mul_ite,mul_comm]
  · have sq' r : w r*(a r)^2 = ∑ U, ∑ V, (c U*c V)*(w r*(h U r*h V r)) := by
      rw [rep,sq,sum_mul,mul_sum]; apply sum_congr rfl; intro U _; rw [mul_sum,mul_sum]
      apply sum_congr rfl; intro V _; ring
    simp_rw [sq']; rw [sum_comm]; apply Eq.trans (sum_congr rfl fun U _ => sum_comm ..)
    simp_rw [← mul_sum,gram]; simp only [mul_ite,mul_zero]
    simp_rw [ite_and,sum_ite_eq,mem_univ,ite_true,sum_filter]
    apply sum_congr rfl; intro U _; split <;> simp [c]; ring

end BooleanCube
