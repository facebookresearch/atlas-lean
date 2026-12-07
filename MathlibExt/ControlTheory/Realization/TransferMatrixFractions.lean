/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Rational transfer matrices with a common denominator

For a finite state index type over a field, the entries of the transfer matrix lie in the
field of rational functions. The characteristic polynomial gives a common denominator even
when some entries admit cancellation.

## References

* Karl Johan Åström and Richard M. Murray, *Feedback Systems: An Introduction for Scientists
  and Engineers*, 2nd ed., Princeton University Press, §9.2, equation (9.4). The adjugate
  formula writes the state-space transfer formula there over an arbitrary field.
  <https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_24Jul2020.pdf>
-/

public section

open Matrix
open scoped Polynomial

namespace ControlTheory.RatMatrix

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Rational transfer matrix.** For a finite state index type over a field, the `(i,j)` entry
of the transfer matrix of `(A,B,C,D)` is the image in `RatFunc K` of the polynomial
`(C adj(XI - A) B) i j + D i j * A.charpoly`, divided by the image of `A.charpoly`.
The constant matrix entries are embedded as constant polynomials, and the denominator need
not be reduced. This is the adjugate form of Åström–Murray, §9.2, equation (9.4). -/
noncomputable def rationalTransferMatrix
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (D : Matrix p m K) :
    Matrix p m (RatFunc K) :=
  Matrix.of fun i j =>
    algebraMap K[X] (RatFunc K)
      ((C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C) i j +
        Polynomial.C (D i j) * A.charpoly) / algebraMap K[X] (RatFunc K) A.charpoly

/-- **Clearing the transfer matrix denominator.** For a finite state index type over a field,
multiplying a transfer entry by the characteristic polynomial in `RatFunc K` gives the image
of the corresponding entry of `C adj(XI - A) B + D * A.charpoly`, with `B`, `C` and `D`
embedded as constant polynomials. -/
theorem rationalTransferMatrix_apply_mul_charpoly
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (D : Matrix p m K) (i : p) (j : m) :
    rationalTransferMatrix A B C D i j * algebraMap K[X] (RatFunc K) A.charpoly =
      algebraMap K[X] (RatFunc K)
        ((C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C) i j +
          Polynomial.C (D i j) * A.charpoly) := by
  rw [rationalTransferMatrix, Matrix.of_apply,
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero)]

end ControlTheory.RatMatrix
