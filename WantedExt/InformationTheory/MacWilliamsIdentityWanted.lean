/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.CharZero

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace Cslib.CodingTheory.LinearCode

/-- The integer weight enumerator of a finite linear code, with `X 0` representing `x`
and `X 1` representing `y`: the sum of `x^(n - wt(c)) * y^wt(c)` over its codewords. -/
noncomputable def weightEnumerator {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (code : LinearCode F (Fin n)) : MvPolynomial (Fin 2) ℤ := by
  classical
  letI := Fintype.ofFinite code
  exact ∑ c : code, X 0 ^ (n - hammingNorm (c : Fin n → F)) *
    X 1 ^ hammingNorm (c : Fin n → F)

/-- **MacWilliams identity.** Let `F` be a finite field with `q = Fintype.card F` elements
and let `C` be a linear code of finite length `n`. Its dual is taken under the standard
bilinear form `∑ i, u i * v i`. For the integer weight enumerator
`W_C(x, y) = ∑ c ∈ C, x^(n - wt(c)) * y^wt(c)`, the rational polynomial identity is
`W_{C.dual}(x, y) = (1 / |C|) * W_C(x + (q - 1) * y, x - y)`.
The finite-field and finite-length assumptions include the zero code and length zero.

Sources: V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (draft),
Exercise 2.36 (the binary case),
https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf;
F. J. MacWilliams, "A theorem on the distribution of weights in a systematic code",
Bell System Technical Journal 42 (1963), 79–94 (the general identity). -/
theorem_wanted macWilliams_identity {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    MvPolynomial.map (Int.castRingHom ℚ) (weightEnumerator C.dual) =
      MvPolynomial.C (1 / (Nat.card C : ℚ)) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℚ))
          ![X 0 + MvPolynomial.C ((Fintype.card F : ℚ) - 1) * X 1,
            X 0 - X 1] (weightEnumerator C)

end Cslib.CodingTheory.LinearCode
