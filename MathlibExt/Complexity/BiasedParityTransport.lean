/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real

/-- **Parity coefficients under a change to nonidentical product biases.**
For a real response on $n$ bits let $a_T$ be its ordinary uniform parity coefficients,
encoding true as $+1$. Independently set bit $i$ true with probability $0<p_i<1$;
put $u_i=2p_i-1$ and $s_i=\sqrt{1-u_i^2}$. The expected response times the product of
centered standardized signs on $S$ equals the sum over $T\supseteq S$ of
$a_T\prod_{i\in S}s_i\prod_{i\in T\setminus S}u_i$. In particular a uniform expansion
of degree at most $k$ still has no coefficients on larger sets in the new basis.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, equation (8.5), p. 221, and the displayed formula in Exercise 8.25(b), p.
238. The exercise asks for a derivative formula in nonidentical biases. Definition 8.32 and
Proposition 8.33, p. 215, with the remark in the chapter introduction, p. 207, that the chapter
also covers different biases, give the degree-preservation conclusion (not read; unverified).
Proposition 2.19, p. 47, gives the expansion of a derivative (not read; unverified). The
explicit sum over supersets, with true representing the positive sign, is derived here from it
and Exercise 8.25(b). -/
theorem biased_parity_transport {n : ℕ} (f : BoolCube n → ℝ) (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    let u := fun i => 2*p i-1
    let s := fun i => sqrt (1-(u i)^2)
    let wt := fun (x : BoolCube n) => ∏ i, if x i then p i else 1-p i
    let b := fun (S : Finset (Fin n)) => ∑ x : BoolCube n, wt x*f x*
      ∏ i ∈ S, (cubeVal (x i)-u i)/s i
    (∀ S, b S = ∑ T with S ⊆ T, boolFourierCoeff n f T *
      (∏ i ∈ S,s i) * ∏ i ∈ T \ S,u i) ∧
      ∀ k, MultilinearDegreeLE n f k → ∀ S, k < S.card → b S = 0 := by
  classical
  intro u s wt b
  let P (i : Fin n) (v : Bool) := if v then p i else 1-p i
  let z (i : Fin n) v := (cubeVal v-u i)/s i
  have s0 i : 0<s i := sqrt_pos.mpr (by
    dsimp [u]; nlinarith [(hp i).1,(hp i).2,mul_pos (hp i).1 (sub_pos.mpr (hp i).2)])
  have ss i : (s i)^2=1-(u i)^2 := sq_sqrt (by
    dsimp [u]; nlinarith [mul_nonneg (hp i).1.le (sub_nonneg.mpr (hp i).2.le)])
  have factor (S T : Finset (Fin n)) : (∑ x : BoolCube n,wt x*cubeChi n T x*(∏ i ∈ S,z i (x i))) =
      if S⊆T then (∏ i ∈ S,s i) * ∏ i ∈ T \ S,u i else 0 := by
    let a i v := P i v*(if i∈T then cubeVal v else 1)*(if i∈S then z i v else 1)
    have view x : wt x*cubeChi n T x*(∏ i ∈ S,z i (x i))=∏ i,a i (x i) := by
      dsimp only [a]; rw [prod_mul_distrib,prod_mul_distrib]
      simp only [P,wt,cubeChi,prod_ite_mem_eq]
    simp_rw [view]; rw [← Fintype.prod_sum a]
    have val i : (∑ v : Bool,a i v) =
        if i∈S then (if i∈T then s i else 0) else if i∈T then u i else 1 := by
      rw [Fintype.sum_bool]; by_cases H : i∈S <;> by_cases J : i∈T <;>
        simp [a,P,z,cubeVal,H,J] <;> field_simp [(s0 i).ne'] <;> dsimp [u] at * <;> nlinarith [ss i]
    simp_rw [val]; by_cases sub : S⊆T
    · rw [ite_eq_left sub]
      have piece i : (if i∈S then (if i∈T then s i else 0) else if i∈T then u i else 1) =
          (if i∈S then s i else 1)*(if i∈T \ S then u i else 1) := by
        by_cases H : i∈S
        · simp [H,sub H]
        · by_cases J : i∈T <;> simp [H,J]
      simp_rw [piece,prod_mul_distrib,prod_ite_mem_eq]
    · rw [ite_eq_right sub]; obtain ⟨i,hS,hT⟩ := not_subset.mp sub
      apply prod_eq_zero (mem_univ i); simp [hS,hT]
  have eq S : b S=∑ T with S ⊆ T,boolFourierCoeff n f T*(∏ i ∈ S,s i)*∏ i ∈ T \ S,u i := by
    change (∑ x,wt x*f x*(∏ i ∈ S,z i (x i)))=_
    have repl x : wt x*f x*(∏ i ∈ S,z i (x i)) =
        wt x*(∑ T,boolFourierCoeff n f T*cubeChi n T x)*(∏ i ∈ S,z i (x i)) := by
      rw [sum_boolFourierCoeff_mul_cubeChi]
    simp_rw [repl]
    simp only [mul_sum,sum_mul]; rw [sum_comm]; rw [sum_filter]; apply sum_congr rfl; intro T _
    have E x : wt x*(boolFourierCoeff n f T*cubeChi n T x)*(∏ i ∈ S,z i (x i))=
        boolFourierCoeff n f T*(wt x*cubeChi n T x*(∏ i ∈ S,z i (x i))) := by ring
    simp only [E, ← mul_sum,factor]; split_ifs <;> ring
  refine ⟨eq,?_⟩; intro k deg S hS; rw [eq]; apply sum_eq_zero; intro T hT
  rw [deg T (hS.trans_le (card_le_card (mem_filter.mp hT).2))]; ring

end BooleanCube
