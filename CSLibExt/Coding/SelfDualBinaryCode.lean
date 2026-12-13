/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

namespace Cslib.CodingTheory.LinearCode

/-- **Parameters of a binary self-dual code.** If a binary code of finite length equals its dual,
any matrix generating it also checks it. Twice its dimension is its blocklength, and every
word in it has even Hamming weight.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*,
August 26, 2025, Exercise 2.33(1), p. 50, defines self-duality and asks for the half-length
dimension. The dimension identity, the generator/check equivalence and even weights for binary
self-dual codes are proved here.
<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf> The
statement and proof here are this formalization’s own. -/
public theorem selfDual_binary_parameters {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (hC : dual C = C) :
    (∀ {k : ℕ} (G : Matrix (Fin k) ι (ZMod 2)), ofGenerator G = C → ofParityCheck G = C) ∧
    2 * Module.finrank (ZMod 2) C = Fintype.card ι ∧
    ∀ x ∈ C, Even (hammingNorm x) := by
  refine ⟨fun G hG => by rw [← dual_ofGenerator, hG, hC], ?_, ?_⟩
  · have hh := finrank_add_finrank_dual C
    rw [hC] at hh
    simpa only [two_mul] using hh
  · intro x hx
    have hx' : x ∈ dual C := hC.symm ▸ hx
    have h := mem_dual.mp hx' x hx
    have he (a : ZMod 2) : a * a = if a ≠ 0 then 1 else 0 := by fin_cases a <;> decide
    simp only [dotProduct, he, Finset.sum_boole] at h
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp h)

end Cslib.CodingTheory.LinearCode
