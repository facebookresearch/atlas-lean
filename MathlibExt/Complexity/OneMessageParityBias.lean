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

/-- **One-way prediction bias for uniform binary inner product.**
Alice holds a uniform subset $S$ of $n$ coordinates. Independently, Bob holds a uniform sign
vector $x$. Their target is the parity $\chi_S(x)$, the product of the signs indexed by $S$.
Fix a finite nonempty message alphabet $M$ and a sign-valued receiver table for each message.
For any deterministic encoder, the signed prediction bias (twice the success probability
minus one) is the mean over $S$ of the $S$-Fourier coefficient of its chosen table. Its
square is at most $|M|/2^n$. An encoder choosing a largest coefficient for each $S$ attains
the maximum bias, the mean of those maxima, for these fixed receiver tables.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 5, Lemma 5.5 and Theorem 5.6, pp. 66–67.
This one-way calculation specializes the orthogonality argument for the inner-product bound. -/
theorem one_message_parity_bias {n : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (g : M → BoolCube n → ℝ) (sg : ∀ m x, g m x = 1 ∨ g m x = -1) :
    let bias := fun send : Finset (Fin n) → M =>
      𝔼 S, 𝔼 x, g (send S) x * cubeChi n S x
    (∀ send, bias send = 𝔼 S, boolFourierCoeff n (g (send S)) S) ∧
      (∀ send, (bias send)^2 * (2:ℝ)^n ≤ Fintype.card M) ∧
      ∃ opt, (∀ S m, boolFourierCoeff n (g m) S ≤ boolFourierCoeff n (g (opt S)) S) ∧
        ∀ send, bias send ≤ bias opt := by
  classical
  intro bias
  let c m S := boolFourierCoeff n (g m) S
  have ident send : bias send = 𝔼 S, c (send S) S := by
    simp only [bias,c,boolFourierCoeff,Fintype.expect_eq_sum_div_card]
  have energy m : ∑ S, (c m S)^2 = 1 := by
    rw [show (∑ S, (c m S)^2) = 𝔼 x, g m x ^ 2 from
      (expect_sq_eq_sum_boolFourierCoeff_sq _).symm]
    have sqr x : g m x ^ 2 = 1 := by rcases sg m x with h|h <;> norm_num [h]
    simp [sqr]
  refine ⟨ident,?_,?_⟩
  · intro send
    have bound : (∑ S, c (send S) S ^ 2) ≤ Fintype.card M := calc
      _ ≤ ∑ S, ∑ m, c m S ^ 2 := sum_le_sum fun S _ =>
        single_le_sum (fun m _ => sq_nonneg (c m S)) (mem_univ (send S))
      _ = _ := by rw [sum_comm]; simp [energy]
    have cs := expect_mul_sq_le_sq_mul_sq univ (fun S => c (send S) S) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Fintype.expect_const] at cs
    rw [ident]; apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp
    apply cs.trans; rw [Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    gcongr
  · choose opt _ best using fun S => exists_max_image univ (fun m => c m S) univ_nonempty
    exact ⟨opt,fun S m => best S m (mem_univ _),fun send => by
      rw [ident,ident]; exact expect_le_expect fun S _ => best S _ (mem_univ _)⟩

end MathlibExt.Computability.CommunicationComplexity
