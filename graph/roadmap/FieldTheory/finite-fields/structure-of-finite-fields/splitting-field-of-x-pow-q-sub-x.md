# A field with $p^n$ elements is a splitting field of $X^{p^n} - X$ over $\mathbb{F}_p$

Let $p$ be a prime, $n$ a natural number and $F$ a finite [field](../../../Algebra/rings-and-fields/field.md) with exactly $p^n$ elements that is an algebra over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$. Then $F$ is a splitting field of the polynomial $X^{p^n} - X \in \mathbb{F}_p[X]$ over $\mathbb{F}_p$: this polynomial factors into linear factors in $F[X]$, and $F$ is generated over $\mathbb{F}_p$ by its roots. Splitting fields are as in [Every polynomial over a field has a splitting field](../../extensions-and-closure/splitting-field-existence.md).

## Remarks

Milne (Proposition 4.20) and Conrad (Theorem 2.7, p. 5) deduce that any two fields with $p^n$ elements are isomorphic: [Alg equiv of card eq](../nonempty-alg-equiv-of-card-eq.md).

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Lemma 2.1, p. 3.
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 4, Proposition 4.20, second sentence, p. 53.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`FiniteField.isSplittingField_of_card_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/GaloisField.lean#L140 "FiniteField.isSplittingField_of_card_eq"), in `Mathlib.FieldTheory.Finite.GaloisField`.
