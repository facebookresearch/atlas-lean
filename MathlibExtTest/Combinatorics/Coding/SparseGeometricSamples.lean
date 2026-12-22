/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.SparseGeometricSamples
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Polynomial MathlibExt.Combinatorics.Coding

namespace MathlibExtTest.Combinatorics.Coding.SparseGeometricSamples

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev K := ZMod 5

private lemma powers_distinct : Function.Injective (fun j : Fin 4 ↦ (2 : K) ^ (j : ℕ)) := by
  have h : ∀ i j : Fin 4, (2 : K) ^ (i : ℕ) = 2 ^ (j : ℕ) → i = j := by decide
  exact fun _ _ ↦ h _ _

/-- **Four samples versus three over the field of five elements.** With $α=2$, degree bound
four and sparsity two, $X^3+X^2$ and $-(X+1)$ each have two nonzero coefficients. Both have
degree below four. The nodes $1,2,2^2,2^3$ are distinct; at $2,2^2,2^3$ the polynomials
agree, while at $2^4$ they take different values.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(1), pp. 262–263, asks for the sufficiency of
$2t$ samples. The two polynomials over the five-element field exhibiting failure at three
samples are chosen here. -/
public theorem three_samples_collide :
    let p := (X ^ 3 + X ^ 2 : (ZMod 5)[X])
    let q := -(X + 1 : (ZMod 5)[X])
    Function.Injective (fun j : Fin 4 ↦ (2 : ZMod 5) ^ (j : ℕ)) ∧
      p.support.card = 2 ∧ q.support.card = 2 ∧ p.degree < (4 : ℕ) ∧ q.degree < (4 : ℕ) ∧
      (∀ j : Fin 3, p.eval (2 ^ (j.val + 1)) = q.eval (2 ^ (j.val + 1))) ∧
      p.eval (2 ^ 4) ≠ q.eval (2 ^ 4) := by
  intro p q
  have hp : p.support = {3, 2} := by
    ext i
    simp only [p, mem_support_iff, coeff_add, coeff_X_pow, Finset.mem_insert, Finset.mem_singleton]
    by_cases h₃ : i = 3 <;> by_cases h₂ : i = 2 <;> simp_all
  have hq : q.support = {1, 0} := by
    rw [show q = _ from rfl, support_neg]
    ext i
    simp only [mem_support_iff, coeff_add, coeff_X, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h₁ : i = 1 <;> by_cases h₀ : i = 0 <;> simp_all [eq_comm]
  refine ⟨powers_distinct, by simp [hp], by simp [hq], ?_, ?_, ?_, ?_⟩
  · apply (degree_add_le ..).trans_lt (max_lt ?_ ?_) <;> rw [degree_X_pow] <;> decide
  · dsimp [q]; rw [degree_neg]
    apply (degree_add_le ..).trans_lt (max_lt ?_ ?_)
    · rw [degree_X]; decide
    · rw [degree_one]; decide
  · simp only [p, q, eval_add, eval_pow, eval_X, eval_neg, eval_one]; decide
  · simp only [p, q, eval_add, eval_pow, eval_X, eval_neg, eval_one]; decide

example {p q : K[X]} (hp : p.degree < (4 : ℕ)) (hq : q.degree < (4 : ℕ))
    (hsp : p.support.card ≤ 2) (hsq : q.support.card ≤ 2)
    (hs : ∀ j : Fin 4, p.eval (2 ^ (j.val + 1)) = q.eval (2 ^ (j.val + 1))) : p = q :=
  sparse_geometric_samples_unique (F := K) (n := 4) (t := 2) (ℓ := 4)
    (by decide : (2 : K) ≠ 0) powers_distinct
    (by decide : 2 * 2 ≤ 4) hp hq hsp hsq hs

end MathlibExtTest.Combinatorics.Coding.SparseGeometricSamples
