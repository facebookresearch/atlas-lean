/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# Finite intersections with a common primary radical

For a prime ideal `P` of a commutative ring `A`, the intersection of a nonempty finite family of
`P`-primary ideals of `A` is primary and its radical is `P`. The proof combines Mathlib's
`Ideal.isPrimary_finsetInf` and `Ideal.radical_finset_inf`.

## Main results

* `Ideal.isPrimary_finsetInf_and_radical_finsetInf_eq`

## References

* J. S. Milne, *A Primer of Commutative Algebra*, v4.03 (2020), Proposition 19.6, p. 90,
  https://www.jmilne.org/math/xnotes/CA.pdf.
* D. Abramovich, *Primary decompositions*, MA 252 notes (2017), slide 5,
  https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch4.pdf.
-/

public section

namespace Ideal

/-- **Finite intersections with a common primary radical.** Fix a prime ideal `P` of a
commutative ring `A` with identity. For any nonempty finite family `(Q i)` of `P`-primary ideals
of `A`, indexed by `i ∈ E`, the ideal `⋂ i ∈ E, Q i` (the infimum `E.inf Q`) is primary and its
radical is `P`. Here an ideal is `P`-primary when it is primary and its radical is `P`.

The hypothesis `_hP` that `P` is prime is the sources' setting; the proof does not use it,
because the radical of a primary ideal is prime and `E` is nonempty.

Source: J. S. Milne, *A Primer of Commutative Algebra*, v4.03 (2020), Proposition 19.6, p. 90,
https://www.jmilne.org/math/xnotes/CA.pdf; D. Abramovich, *Primary decompositions*, MA 252
notes (2017), slide 5, https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch4.pdf. -/
theorem isPrimary_finsetInf_and_radical_finsetInf_eq {A ι : Type*} [CommRing A]
    {P : Ideal A} (_hP : P.IsPrime) {E : Finset ι} (hE : E.Nonempty) {Q : ι → Ideal A}
    (hQ : ∀ i ∈ E, (Q i).IsPrimary ∧ (Q i).radical = P) :
    (E.inf Q).IsPrimary ∧ (E.inf Q).radical = P := by
  obtain ⟨j, hj⟩ := hE
  have hrad : ∀ ⦃i⦄, i ∈ E → (Q i).radical = (Q j).radical := fun i hi =>
    (hQ i hi).2.trans (hQ j hj).2.symm
  exact ⟨isPrimary_finsetInf hj (fun i hi => (hQ i hi).1) hrad,
    (radical_finset_inf hj hrad).trans (hQ j hj).2⟩

end Ideal
