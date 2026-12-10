# Every element of a field with $q$ elements satisfies $a^q = a$

Let $F$ be a finite [field](../../../Algebra/rings-and-fields/field.md) with $q$ elements. Then $a^q = a$ for every $a \in F$, the element $0$ included. In other words, every element of $F$ is a root of the polynomial $X^q - X$.

## Remarks

The credited Mathlib declaration has weaker hypotheses: it proves $a^q = a$ for every element $a$ of a finite group with zero $K$ with $q$ elements, that is, a finite monoid with an absorbing element $0 \ne 1$ in which every nonzero element has a multiplicative inverse. Every finite field is such a structure.

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Section 5, opening paragraph, p. 10.
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 4, section "Finite fields", second paragraph, p. 53, for a field with $q = p^n$ elements of degree $n$ over $\mathbb{F}_p$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`FiniteField.pow_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L227 "FiniteField.pow_card"), in `Mathlib.FieldTheory.Finite.Basic`.
