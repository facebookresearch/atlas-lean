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

For an ideal `P` of a commutative semiring `A`, the intersection of a nonempty finite family of
ideals of `A` that are primary with radical `P` is primary and its radical is `P`. The proof
combines Mathlib's `Ideal.isPrimary_finsetInf` and `Ideal.radical_finset_inf`. Such an ideal `P`
is prime, being the radical of a primary ideal, so the form for a prime ideal `P` of a commutative
ring follows.

## Main results

* `Ideal.isPrimary_finsetInf_and_radical_finsetInf_eq_of_radical_eq`: the general statement.
* `Ideal.isPrimary_finsetInf_and_radical_finsetInf_eq`: the same statement for a prime ideal `P`
  of a commutative ring.

## References

* [J. S. Milne, *A Primer of Commutative Algebra* (Proposition 19.6, p. 90)][milne2020primer]
* [D. Abramovich, *Primary decompositions* (slide 5)][abramovich2017primary]
-/

public section

namespace Ideal

/-- **Finite intersections with a common primary radical in a commutative semiring.** Let `P` be
an ideal of a commutative semiring `A`. For any nonempty finite family `(Q i)` of ideals of `A`,
indexed by `i ∈ E`, each primary with radical `P`, the ideal `⋂ i ∈ E, Q i` (the infimum
`E.inf Q`) is primary and its radical is `P`.

The sources state this for commutative rings with identity; the case of commutative semirings is
derived here, from Mathlib's `Ideal.isPrimary_finsetInf` and `Ideal.radical_finset_inf`.

Source: [J. S. Milne, *A Primer of Commutative Algebra* (Proposition 19.6, p. 90)][milne2020primer];
[D. Abramovich, *Primary decompositions* (slide 5)][abramovich2017primary]. -/
theorem isPrimary_finsetInf_and_radical_finsetInf_eq_of_radical_eq {A ι : Type*}
    [CommSemiring A] {P : Ideal A} {E : Finset ι} (hE : E.Nonempty) {Q : ι → Ideal A}
    (hQ : ∀ i ∈ E, (Q i).IsPrimary ∧ (Q i).radical = P) :
    (E.inf Q).IsPrimary ∧ (E.inf Q).radical = P := by
  obtain ⟨j, hj⟩ := hE
  have hrad : ∀ ⦃i⦄, i ∈ E → (Q i).radical = (Q j).radical := fun i hi =>
    (hQ i hi).2.trans (hQ j hj).2.symm
  exact ⟨isPrimary_finsetInf hj (fun i hi => (hQ i hi).1) hrad,
    (radical_finset_inf hj hrad).trans (hQ j hj).2⟩

/-- **Finite intersections with a common primary radical.** Fix a prime ideal `P` of a
commutative ring `A` with identity. For any nonempty finite family `(Q i)` of `P`-primary ideals
of `A`, indexed by `i ∈ E`, the ideal `⋂ i ∈ E, Q i` (the infimum `E.inf Q`) is primary and its
radical is `P`. Here an ideal is `P`-primary when it is primary and its radical is `P`.

The proof applies `isPrimary_finsetInf_and_radical_finsetInf_eq_of_radical_eq`, which needs no
hypothesis on `P`. `P` is prime anyway, being the radical of a primary ideal
([J. S. Milne, *A Primer of Commutative Algebra* (Proposition 19.2, p. 89)][milne2020primer]).
The hypothesis `_hP` keeps the wording of the page this theorem states.

Source: [J. S. Milne, *A Primer of Commutative Algebra* (Proposition 19.6, p. 90)][milne2020primer];
[D. Abramovich, *Primary decompositions* (slide 5)][abramovich2017primary]. -/
theorem isPrimary_finsetInf_and_radical_finsetInf_eq {A ι : Type*} [CommRing A]
    {P : Ideal A} (_hP : P.IsPrime) {E : Finset ι} (hE : E.Nonempty) {Q : ι → Ideal A}
    (hQ : ∀ i ∈ E, (Q i).IsPrimary ∧ (Q i).radical = P) :
    (E.inf Q).IsPrimary ∧ (E.inf Q).radical = P :=
  isPrimary_finsetInf_and_radical_finsetInf_eq_of_radical_eq hE hQ

end Ideal
