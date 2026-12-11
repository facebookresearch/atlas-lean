/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace LocalTestWanted

open Finset
open scoped BigOperators

open BooleanCube

private lemma independent_product {U : Type*} [Fintype U] (q : ℕ) (w : Fin q → U → ℝ) :
    (𝔼 s : Fin q → U, ∏ i, w i (s i)) = ∏ i, 𝔼 u, w i u := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
private lemma law {U : Type*} [Fintype U] [Nonempty U] {q : ℕ} (out : Fin q → U → Bool)
    (D : (Fin q → Bool) → Bool) :
    (𝔼 s : Fin q → U, if D (fun i => out i (s i)) then (1:ℝ) else 0) =
      ∑ a : Fin q → Bool, (if D a then 1 else 0) *
        ∏ i, ((1 + cubeVal (a i)*(𝔼 u, cubeVal (out i u)))/2) := by
  classical
  have ind (a : Fin q → Bool) (s : Fin q → U) :
      (∏ i, if out i (s i) = a i then (1:ℝ) else 0) =
        if (fun i => out i (s i)) = a then 1 else 0 := by
    split
    · rename_i eq; simp [show ∀ i, out i (s i) = a i from congrFun eq]
    · rename_i ne; obtain ⟨i,h⟩ := not_forall.mp (fun e => ne (funext e))
      exact prod_eq_zero (mem_univ i) (ite_eq_right h)
  have expand (s : Fin q → U) : (if D (fun i => out i (s i)) then (1:ℝ) else 0) =
      ∑ a : Fin q → Bool, (if D a then 1 else 0) * ∏ i, if out i (s i) = a i then 1 else 0 := by
    simp_rw [ind]; simp
  have prob (i : Fin q) b : (𝔼 u, if out i u = b then (1:ℝ) else 0) =
      (1+cubeVal b*(𝔼 u, cubeVal (out i u)))/2 := by
    have eq u : (if out i u = b then (1:ℝ) else 0) =
      (1+cubeVal b*cubeVal (out i u))/2 := by
      cases h : out i u <;> cases b <;> norm_num [h]
    simp_rw [eq]
    simp only [div_eq_mul_inv, ← expect_mul,expect_add_distrib,Fintype.expect_const, ← mul_expect]
  simp_rw [expand]; rw [expect_sum_comm]; apply sum_congr rfl; intro a _
  rw [← mul_expect,independent_product q (fun i u => if out i u = a i then (1:ℝ) else 0)]
  simp_rw [prob]

/-- **Compiling sign folding and noise into local queries.** A Boolean verifier makes $q$
nonadaptive queries to a table on the sign cube. For each query independently, choose a fair
sign and a mask from a nonempty uniform finite seed set. Negate the whole query if the sign
is negative, multiply it coordinatewise by the mask, query the table, and correct the returned
sign by the chosen sign. For each original verifier seed, this is exactly the acceptance
probability obtained by sampling independent sign answers with means given by the odd part of
the mask-averaged table. The decision predicate and query count do not change. On dictator
$i$, an accepting seed retains acceptance with probability at least $(1-p_i)^q$, where $p_i$
is the mask's probability of flipping coordinate $i$. This includes independent coordinate
noise and does not require that the original queries be distinct.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercises 7.23–7.25, pp. 199–200, ask about sign folding and smoothing a
local test by the usual cube noise. The single transformation for arbitrary finite mask laws,
its conditional acceptance identity and coordinate-specific dictator guarantee are proved
here. -/
theorem smooth_fold_local_test {n q : ℕ} {R U : Type*} [Fintype U] [Nonempty U]
    (T : LocalTest (BoolCube n) Bool R (Fin q)) (mask : U → BoolCube n) (r : R) :
    let query := fun (i : Fin q) (v : Bool × U) => cubeMul
      (fun j => T.query (r,i) j == v.1) (mask v.2)
    let acceptance := fun (f : BoolCube n → Bool) => 𝔼 s : Fin q → Bool × U,
      if T.decision r (fun i => f (query i (s i)) == (s i).1) then (1:ℝ) else 0
    let smooth := fun (f : BoolCube n → Bool) (x : BoolCube n) =>
      𝔼 u, cubeVal (f (cubeMul x (mask u)))
    (∀ f, acceptance f = ∑ a : Fin q → Bool, (if T.decision r a then 1 else 0) * ∏ i,
      (1+cubeVal (a i)*((smooth f (T.query (r,i)) - smooth f (fun j => !(T.query (r,i) j)))/2))/2) ∧
    ∀ j : Fin n, T.decision r (fun i => T.query (r,i) j) = true →
      (𝔼 u, if mask u j then (1:ℝ) else 0)^q ≤ acceptance (fun x => x j) := by
  classical
  intro query acceptance smooth; constructor
  · intro f; dsimp only [acceptance]
    rw [law (fun i (v : Bool × U) => f (query i v) == v.1) (T.decision r)]
    have avg (i) : (𝔼 v : Bool × U, cubeVal (f (query i v) == v.1)) =
        (smooth f (T.query (r,i))-smooth f (fun j => !(T.query (r,i) j)))/2 := by
      rw [← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
      simp [query,smooth,sub_eq_add_neg,expect_neg_distrib]
    simp_rw [avg]
  · intro j pass
    have exactbit (i : Fin q) (v : Bool × U) :
        (query i v j == v.1) = (T.query (r,i) j == mask v.2 j) := by
      dsimp [query,cubeMul]; cases T.query (r,i) j <;> cases mask v.2 j <;> cases v.1 <;> decide
    have comp (s : Fin q → Bool × U) : (∏ i, if mask (s i).2 j then (1:ℝ) else 0) ≤
        if T.decision r (fun i => query i (s i) j == (s i).1) then 1 else 0 := by
      by_cases ok : ∀ i, mask (s i).2 j = true
      · simp [exactbit,ok,pass]
      · obtain ⟨i,hi⟩ := not_forall.mp ok
        rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]; split <;> norm_num
    have h := expect_le_expect (s := univ) (fun s _ => comp s)
    rw [independent_product q (fun _ (v : Bool × U) => if mask v.2 j then (1:ℝ) else 0)] at h
    have av : (𝔼 v : Bool × U, if mask v.2 j then (1:ℝ) else 0) =
        𝔼 u, if mask u j then 1 else 0 := by
      rw [← univ_product_univ,expect_product]; exact Fintype.expect_const _
    simpa only [av,prod_const,card_univ,Fintype.card_fin] using h

end LocalTestWanted
