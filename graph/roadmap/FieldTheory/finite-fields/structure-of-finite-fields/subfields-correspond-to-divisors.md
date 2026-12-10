# The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$

Let $p$ be a prime, $n \ge 1$ an integer and $F$ a [field](../../../Algebra/rings-and-fields/field.md) with $p^n$ elements. Every [subfield](../../../Algebra/rings-and-fields/subfield.md) of $F$ has $p^d$ elements for some positive divisor $d$ of $n$, and for each positive divisor $d$ of $n$ the field $F$ has exactly one subfield with $p^d$ elements.

## Remarks

The source's claims beyond the statement above. Over a general finite base field Conrad states that "for each $d$ dividing $n$ there is a unique field between $\mathbb{F}_q$ and $\mathbb{F}_{q^n}$ of order $q^d$, which is $\{t \in \mathbb{F}_{q^n} : t^{q^d} = t\}$" (Theorem 5.2, p. 10). For the finite subfields of an algebraic closure of $\mathbb{F}_p$, Milne states "$\mathbb{F}_{p^m} \subset \mathbb{F}_{p^n} \iff m \mid n$" (Proposition 4.23, p. 54).

Mathlib states the related embedding criterion [`FiniteField.nonempty_algHom_iff_finrank_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/GaloisField.lean#L310 "FiniteField.nonempty_algHom_iff_finrank_dvd"): for a field $F$, a field extension $K$ of $F$ and a field $L$ with finitely many elements that is an extension of $F$, there is an $F$-algebra homomorphism $K \to L$ if and only if $[K : F]$ divides $[L : F]$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../Algebra/rings-and-fields/subfield.md)

## Proof depends on

- [Every element of a field with $q$ elements satisfies $a^q = a$](every-element-is-a-root-of-x-pow-q-sub-x.md)
- [A field with $p^n$ elements is a splitting field of $X^{p^n} - X$ over $\mathbb{F}_p$](splitting-field-of-x-pow-q-sub-x.md)
- [A finite subgroup of the units of an integral domain is cyclic](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Theorem 2.8, p. 5.
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 4, Corollary 4.21, p. 53, for the existence and uniqueness of the subfield with $p^d$ elements for each positive divisor $d$ of $n$.
