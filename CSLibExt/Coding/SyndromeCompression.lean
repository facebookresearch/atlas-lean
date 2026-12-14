/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BoundedDistanceBSC

/-!
# Syndrome compression gives a decoder for the binary symmetric channel

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.2, Proposition 16.2.1, p. 313. The source gives the per-message
error bound for $m$ syndrome bits and message length $n-m$, using binary matrices with $GH=0$
and $GG^*=I$. The version proved here uses $k$ for the syndrome width and $\max\{n-k,0\}$
message bits, including the empty message when $k>n$; it asserts no running time.
-/

public section

namespace Cslib.CodingTheory.SyndromeCompression

open Matrix MeasureTheory BoundedDistanceBSC

/-- **From syndrome compression to BSC decoding.** Suppose a decompressor $D$ reconstructs the
Bernoulli noise $Z\in\mathbb F_2^n$ from the $k$-bit syndrome $ZH$, except with probability at
most $\tau$. Let $G$ and $R$ satisfy $GH=0$ and $GR=I$. Encode each $\max\{n-k,0\}$-bit message
$m$ as $mG$ and decode the received word $y$ as $(y-D(yH))R$. For every $m$, the probability that
this decoder returns a different message is at most $\tau$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.2, Proposition 16.2.1, p. 313. The source gives the per-message
error bound for $m$ syndrome bits and message length $n-m$, using binary matrices with $GH=0$
and $GG^*=I$. The version proved here uses $k$ for the syndrome width and $\max\{n-k,0\}$
message bits, including the empty message when $k>n$; it asserts no running time. -/
theorem bsc_error_le_of_syndrome_compression {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) (ZMod 2)) (G : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (R : Matrix (Fin n) (Fin (n - k)) (ZMod 2)) (hH : G * H = 0) (hR : G * R = 1)
    (D : (Fin k → ZMod 2) → Fin n → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {τ : ℝ}
    (hD : (bscMeasure n p hp₀ hp₁).real {z | D (z ᵥ* H) ≠ z} ≤ τ) :
    let decode := fun y : Fin n → ZMod 2 ↦ (y - D (y ᵥ* H)) ᵥ* R
    ∀ m : Fin (n - k) → ZMod 2, (bscMeasure n p hp₀ hp₁).real
      {z | decode (m ᵥ* G + z) ≠ m} ≤ τ := by
  intro decode m
  have : IsProbabilityMeasure (bscMeasure n p hp₀ hp₁) := by unfold bscMeasure; infer_instance
  apply le_trans (measureReal_mono ?_) hD
  intro z hbad hgood
  apply hbad
  simp only [decode, add_vecMul, vecMul_vecMul, hH, vecMul_zero, zero_add, hgood,
    add_sub_cancel_right, hR, vecMul_one]

end Cslib.CodingTheory.SyndromeCompression
