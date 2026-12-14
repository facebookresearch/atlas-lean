/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# The least prime containing a primary ideal

For a primary ideal `Q` of a commutative ring, the radical `√Q` is the least prime ideal
containing `Q`: it is prime (`Ideal.isPrime_radical`), it contains `Q`, and it lies in every
prime ideal containing `Q`, since the radical is monotone and a prime ideal is its own radical.

## Main results

* `Ideal.isLeast_radical_of_isPrimary`

## References

* J. S. Milne, *A Primer of Commutative Algebra*, v4.03, Proposition 19.2, p. 89,
  https://www.jmilne.org/math/xnotes/CA.pdf.
-/

@[expose] public section

namespace Ideal

/-- **The least prime containing a primary ideal.** Let `Q` be a primary ideal of a commutative
ring `A`. Among the prime ideals of `A` that contain `Q`, the radical `√Q` is the least under
inclusion: `√Q` is a prime ideal containing `Q`, and `√Q ≤ P` for every prime ideal `P` with
`Q ≤ P`.

Source: J. S. Milne, *A Primer of Commutative Algebra*, v4.03, Proposition 19.2, p. 89,
https://www.jmilne.org/math/xnotes/CA.pdf. -/
theorem isLeast_radical_of_isPrimary {A : Type*} [CommRing A] {Q : Ideal A}
    (hQ : Q.IsPrimary) :
    IsLeast {P : Ideal A | P.IsPrime ∧ Q ≤ P} Q.radical :=
  ⟨⟨Ideal.isPrime_radical hQ, Ideal.le_radical⟩,
    fun _ ⟨hP, hQP⟩ => (Ideal.radical_mono hQP).trans_eq hP.radical⟩

end Ideal
