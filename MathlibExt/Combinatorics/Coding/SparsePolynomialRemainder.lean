/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Binary modular powering for sparse polynomial reduction

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7.3, Lemma D.7.5, p. 538.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace MathlibExt.Combinatorics.Coding.SparsePolynomialRemainder

open Polynomial

variable {F : Type*} [Field F]

private def scan {A : Type*} (mul : A → A → A) (one base : A) : List Bool → A × ℕ
  | [] => (one, 0)
  | b :: bs =>
    let p := scan mul one base bs
    let sq := mul p.1 p.1
    if b then (mul sq base, p.2 + 2) else (sq, p.2 + 1)

/-- **Counted binary modular power.** For a monic polynomial modulus $f$ over a field, process the
bits of $e$ by squaring the current residue and, for a set bit, multiplying by the residue of
$X$. Both products are immediately reduced using monic division. The result is a pair: the
polynomial residue and the number of modular multiplications performed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Lemma D.7.5, p. 538 (modular powering). -/
noncomputable def power (f : F[X]) (e : ℕ) : F[X] × ℕ :=
  scan (fun a b ↦ (a * b) %ₘ f) (1 %ₘ f) (X %ₘ f) e.bits

/-- **Power and exact operation count.** For a field $F$, monic $f\in F[X]$, and natural $e$,
the residue is $X^e\bmod f$. The count is the number of binary digits plus the number of set
bits; for $e=0$ both are zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7.3, Lemma D.7.5, p. 538. The proof uses repeated
squaring with logarithmically many multiplications. The exact digit-length plus popcount count
for this loop, including zero cost at e=0, is proved here. -/
theorem power_spec (f : F[X]) (e : ℕ) :
    (power f e).1 = X ^ e %ₘ f ∧ (power f e).2 = e.bits.length + e.bits.count true := by
  induction e using Nat.binaryRec' with
  | zero => simp [power, scan]
  | bit b e hb ih =>
    let mul (a b : F[X]) := (a * b) %ₘ f
    have hsq : mul (power f e).1 (power f e).1 = X ^ (2 * e) %ₘ f := by
      rw [ih.1, show 2 * e = e + e by omega, pow_add]
      exact (mul_modByMonic ..).symm
    have hstep : power f (Nat.bit b e) =
        (if b then (mul (mul (power f e).1 (power f e).1) (X %ₘ f), (power f e).2 + 2)
        else (mul (power f e).1 (power f e).1, (power f e).2 + 1)) := by
      unfold power
      rw [Nat.bits_append_bit e b hb, scan]
    rw [hstep, Nat.bits_append_bit e b hb, hsq, ih.2]
    cases b
    · simp; omega
    · simp only [↓reduceIte, Nat.bit_true, List.length_cons, List.count_cons_self, pow_succ]
      exact ⟨(mul_modByMonic ..).symm, by omega⟩

/-- **Meaning of the sparse input.** A list of exponent-coefficient pairs $(e,a)$ denotes the
sum of $aX^e$ over its entries. Repeated exponents and zero coefficients are permitted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7.3, Lemma D.7.5, p. 538. The source bounds the
number of nonzero polynomial coefficients. The list presentation here also permits repeated
exponents, zero entries and cancellation. -/
noncomputable def denote (terms : List (ℕ × F)) : F[X] :=
  (terms.map fun t ↦ t.2 • (X ^ t.1 : F[X])).sum

/-- **Sparse reduction.** For a monic polynomial modulus $f$ over a field and a list of
exponent-coefficient pairs, combine the binary modular powers by coefficient scaling and
polynomial addition. The second component sums the modular-multiplication counts, without first
constructing `denote terms`.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Lemma D.7.5, p. 538 (sparse reduction). -/
@[expose] noncomputable def reduce (f : F[X]) : List (ℕ × F) → F[X] × ℕ
  | [] => (0, 0)
  | (e, a) :: ts =>
    let p := power f e
    let acc := reduce f ts
    (a • p.1 + acc.1, p.2 + acc.2)

/-- **Remainder, gcd, and cost bound.** Let $f$ be monic of positive degree over a field and
let a list of $t$ entries represent $h$, with each stored exponent at most $D$. The output
$R$ equals the monic remainder of $h$, satisfies $\deg R<\deg f$, and replacing $h$ by $R$
preserves Euclid's gcd with $f$ as the first argument. At most $2t\lceil\log_2(D+1)\rceil$
modular multiplications are used. The exponent bound concerns stored entries, even if terms cancel.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7.3, Lemma D.7.5, p. 538. The source gives
polynomial time in deg(f), sparsity and log D. Here a monic modulus and exponents bounded per
stored entry yield at most 2t⌈log₂(D+1)⌉ modular multiplications; this is not a bit-time bound. -/
theorem reduce_spec [DecidableEq F] {f : F[X]} (hf : f.Monic) (terms : List (ℕ × F)) {D : ℕ}
    (hD : ∀ t ∈ terms, t.1 ≤ D) :
    (reduce f terms).1 = denote terms %ₘ f ∧ (reduce f terms).1.degree < f.degree ∧
      EuclideanDomain.gcd f (reduce f terms).1 = EuclideanDomain.gcd f (denote terms) ∧
      (reduce f terms).2 ≤ 2 * terms.length * Nat.clog 2 (D + 1) := by
  suffices h : (reduce f terms).1 = denote terms %ₘ f ∧
      (reduce f terms).2 ≤ 2 * terms.length * Nat.clog 2 (D + 1) by
    rw [h.1]
    refine ⟨rfl, degree_modByMonic_lt _ hf, ?_, h.2⟩
    rw [EuclideanDomain.gcd_val f (denote terms %ₘ f), EuclideanDomain.gcd_val f (denote terms),
      ← modByMonic_eq_mod _ hf, (modByMonic_eq_self_iff hf).mpr (degree_modByMonic_lt _ hf),
      modByMonic_eq_mod _ hf]
  induction terms with
  | nil => simp [reduce, denote]
  | cons t ts ih =>
    obtain ⟨e, a⟩ := t
    obtain ⟨he, ht⟩ := List.forall_mem_cons.mp hD
    obtain ⟨hval, hcost⟩ := ih ht
    have hb : e.bits.length ≤ Nat.clog 2 (D + 1) := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
      exact lt_of_lt_of_le (Nat.lt_succ_of_le he) (Nat.le_pow_clog (by decide) _)
    have hcnt : e.bits.count true ≤ e.bits.length := List.count_le_length
    constructor
    · simp only [reduce, (power_spec f e).1, hval, denote, List.map_cons, List.sum_cons,
        add_modByMonic, smul_modByMonic]
    · simp only [reduce, (power_spec f e).2, List.length_cons]
      rw [Nat.mul_add, Nat.add_mul]
      omega

end MathlibExt.Combinatorics.Coding.SparsePolynomialRemainder
