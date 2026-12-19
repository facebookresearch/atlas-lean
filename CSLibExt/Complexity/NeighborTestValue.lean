/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open LocalTestWanted

private lemma law {R : Type*} [Fintype R] {q : ℕ} (read : Fin q → R → Bool)
    (D : (Fin q → Bool) → Bool) :
    (𝔼 e : Fin q → R, if D (fun i => read i (e i)) then (1:ℝ) else 0) =
      ∑ z : Fin q → Bool,(if D z then 1 else 0)*∏ i,𝔼 e,if read i e=z i then (1:ℝ) else 0 := by
  classical
  have factor z : (∏ i,𝔼 e,if read i e=z i then (1:ℝ) else 0) =
      𝔼 e : Fin q → R,if (fun i => read i (e i))=z then (1:ℝ) else 0 := by
    simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ,
      Fintype.card_fin,
      Fintype.card_fun,Nat.cast_pow,Fintype.prod_sum,Fintype.prod_boole,funext_iff]
    apply congrArg (· / _); apply sum_congr rfl; intro x _
    by_cases e : ∀ i, read i (x i)=z i <;> simp [e]
  simp_rw [factor,mul_expect]; rw [← expect_sum_comm]; apply expect_congr rfl; intro e _
  rw [sum_eq_single (fun i => read i (e i))]
  · simp
  · intro z _ ne; simp [Ne.symm ne]
  · simp

open Classical in
/-- **A local test on independent neighbors evaluates the averaged answer table.**
A finite nonempty set of left vertices uses a finite nonempty uniform list of neighbors
at each vertex. Each neighbor returns a Boolean answer at a transported query position.
A nonadaptive test chooses a uniform seed from a finite nonempty set, makes $q$ probes
and applies its Boolean decision rule. Choose a neighbor independently for every probe,
even when positions repeat. Its acceptance equals the mean over left vertices and test
seeds of the multilinear decision value: sum over accepting answer patterns of the product
of the corresponding one-probe probabilities. If $0\le s\le1$, $\lambda>0$, and each
nonexceptional vertex has value at most $s+\lambda$, acceptance at least $s+2\lambda$
forces the exceptional fraction to be at least $\lambda$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.30(b–c), p. 202, asks for a neighbor-average identity and
threshold implication for the reduction associated with Theorem 7.40. The general finite
local-test formulation with independently sampled neighbors is proved here. -/
theorem neighbor_test_value {U R E P V Q : Type*} [Fintype U] [Nonempty U] [Fintype R]
    [Nonempty R] [Fintype E] [Nonempty E] (q : ℕ) (T : LocalTest P Bool R (Fin q))
    (endpt : U → E → V) (move : U → E → P → Q) (ans : V → Q → Bool) :
    let g := fun u x z => 𝔼 e,if ans (endpt u e) (move u e x)=z then (1:ℝ) else 0
    let val := fun u => 𝔼 r,∑ z : Fin q → Bool,(if T.decision r z then 1 else 0)*
      ∏ i,g u (T.query (r,i)) (z i)
    let accept := 𝔼 u,𝔼 r,𝔼 s : Fin q → E,if T.decision r (fun i =>
      ans (endpt u (s i)) (move u (s i) (T.query (r,i)))) then (1:ℝ) else 0
    accept=(𝔼 u,val u) ∧ ∀ (bad : Finset U) (s η : ℝ), 0≤s → s≤1 → 0<η →
      (∀ u ∉ bad,val u ≤ s+η) → s+2*η≤accept → η ≤ (bad.card:ℝ)/Fintype.card U := by
  intro g val accept
  have eq u : (𝔼 r,𝔼 a : Fin q → E,if T.decision r (fun i =>
      ans (endpt u (a i)) (move u (a i) (T.query (r,i)))) then (1:ℝ) else 0) = val u := by
    apply expect_congr rfl; intro r _
    exact law (fun i (e : E) => ans (endpt u e) (move u e (T.query (r,i)))) (T.decision r)
  have val1 u : val u≤1 := by
    rw [← eq]; apply (expect_le_expect (s := univ) _).trans_eq (Fintype.expect_const _)
    intro r _; apply (expect_le_expect (s := univ) _).trans_eq (Fintype.expect_const _)
    intro a _; split <;> norm_num
  have ok : accept=(𝔼 u,val u) := expect_congr rfl fun u _ => eq u
  refine ⟨ok,?_⟩; intro bad s η non cap pos outside big
  have major u : val u ≤ (s+η)+(if u∈bad then (1:ℝ) else 0) := by
    by_cases hit : u∈bad
    · simp only [hit,ite_true]; linarith [val1 u]
    · simpa [hit] using outside u hit
  have h := expect_le_expect (s := univ) fun u _ => major u
  rw [expect_add_distrib,Fintype.expect_const, ← ok] at h
  have count : (∑ u : U,if u∈bad then (1:ℝ) else 0)=bad.card := by simp
  rw [Fintype.expect_eq_sum_div_card,count] at h; linarith

end MathlibExt.Complexity
