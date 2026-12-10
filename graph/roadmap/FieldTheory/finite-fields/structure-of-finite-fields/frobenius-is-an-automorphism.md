# The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$

Let $\mathbb{F}_q$ be a finite [field](../../../Algebra/rings-and-fields/field.md) with $q$ elements and let $F$ be a finite extension field of $\mathbb{F}_q$. Then the map $F \to F$, $t \mapsto t^q$, is an automorphism of the field $F$, and the set of elements of $F$ that it fixes is exactly $\mathbb{F}_q$.

## Remarks

For $q = p$ prime and $F$ any finite field of characteristic $p$, Milne states that the Frobenius endomorphism $a \mapsto a^p$ is an automorphism of $F$ (Chapter 1, paragraph 1.4, pp. 9–10).

Mathlib constructs, for an algebraic extension $L$ of a finite field $K$ with $q$ elements, a $K$-algebra automorphism of $L$, [`FiniteField.frobeniusAlgEquivOfAlgebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L363 "FiniteField.frobeniusAlgEquivOfAlgebraic"), whose underlying map is $x \mapsto x^q$ ([`FiniteField.coe_frobeniusAlgEquivOfAlgebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L366 "FiniteField.coe_frobeniusAlgEquivOfAlgebraic")).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Every element of a field with $q$ elements satisfies $a^q = a$](every-element-is-a-root-of-x-pow-q-sub-x.md)
- [The order of a finite field is a prime power](order-is-a-prime-power.md)

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Section 5, opening paragraph, p. 10.
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 1, paragraph 1.4, pp. 9–10, for $q = p$.
