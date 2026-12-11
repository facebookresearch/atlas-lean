/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.RandomLinearListWitness
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NormNum

/-!
# A three-word list of rank two

In binary length three, the odd center $111$ lies outside the even-parity plane. Its radius-one
list in the plane consists of the three words of weight two. An affine center need not be a
codeword and the three vectors in the list cannot be treated as independent.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace RandomLinearListWitnessTest

open Cslib.CodingTheory Cslib.CodingTheory.RandomLinearListWitness Module Finset

private abbrev F := ZMod 2
private abbrev V := Fin 3 → F
private def parity : V →ₗ[F] F := ∑ j : Fin 3, LinearMap.proj j
private def listWords := (Hamming.ball (fun _ : Fin 3 ↦ (1 : F)) 1).filter fun v ↦ parity v = 0

private lemma dimension : finrank F parity.ker = 2 := by
  have h : parity ≠ 0 := by
    intro he
    have hh := LinearMap.congr_fun he (fun _ ↦ 1)
    exact (by decide : parity (fun _ ↦ 1) ≠ 0) hh
  have hr := Dual.finrank_ker_add_one_of_ne_zero h
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  omega

-- The oversized list contains two independent codewords but no independent triple.
example : listWords.card = 3 ∧ (∃ f : Fin 2 → V, LinearIndependent F f ∧ ∀ j, f j ∈ listWords) ∧
    ¬∃ u : Fin 3 → V, LinearIndependent F u ∧ ∀ j, u j ∈ listWords := by
  have hs : listWords.card = 3 := by decide +kernel
  refine ⟨hs, ?_, ?_⟩
  · have h := rank_witness F listWords (L := 2) (by omega)
    change ∃ f : Fin (Nat.clog (Fintype.card F) (2 + 1)) → V,
      LinearIndependent F f ∧ ∀ j, f j ∈ listWords at h
    rw [show Nat.clog (Fintype.card F) (2 + 1) = 2 by decide] at h
    exact h
  · rintro ⟨u, hu, hw⟩
    have hle : Submodule.span F (Set.range u) ≤ parity.ker := Submodule.span_le.mpr
      (by rintro _ ⟨j, rfl⟩; exact (mem_filter.mp (hw j)).2)
    have h := Submodule.finrank_mono hle
    rw [dimension, finrank_span_eq_card hu, Fintype.card_fin] at h
    omega

/-- **Binary finite-size list failure bound.**
Among binary length-sixteen, dimension-three subspaces, the fraction with three or more words
in some radius-one ball is at most $289/1024$. Each such ball has seventeen words in the ambient
space, and an oversized list forces an independent pair.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise asks for a
high-probability rate criterion, not a numerical example. Here two independent witnesses yield
the finite bound 289/1024 for binary dimension-three subspaces of length sixteen at radius one. -/
theorem binary_bound : badFraction (ZMod 2) 16 3 1 2 ≤ 289 / 1024 := by
  refine (badFraction_le (ZMod 2) (by decide : 3 ≤ 16) 1 2).trans_eq ?_
  rw [ZMod.card]
  norm_num [show Nat.clog 2 (2 + 1) = 2 by decide, sum_range_succ]

end RandomLinearListWitnessTest
