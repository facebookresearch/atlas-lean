# Conjugate elements and their minimal polynomials

Let $R$ be a commutative ring with identity and $A$ a unital $R$-algebra, not necessarily commutative. Write $m_x\in R[X]$ for the chosen minimal polynomial of $x\in A$: a monic polynomial of least degree annihilating $x$ when $x$ is integral over $R$, and the zero polynomial otherwise. For $x,y\in A$, the **conjugate-root relation over $R$** is defined by

$$x\sim_R y\quad\Longleftrightarrow\quad m_x=m_y.$$

No integrality assumption is part of this definition. In particular the comparison uses the same zero-polynomial convention for both arguments.

## Idea

The chosen base ring determines which polynomial is used in the comparison. In the field cases below one can sometimes test the same relation by finding an automorphism, rather than computing two minimal polynomials.

Related reading: [Separable extension](../../separable-and-purely-inseparable-extensions/separable-extension.md).

## Statements

- [Conjugacy by equality of minimal polynomials](equality-of-minimal-polynomials.md) — `IsConjRoot`.
- [Injective algebra maps preserve and reflect conjugacy](transport-by-an-injective-map.md) — shows that changing the ambient algebra by an injective map preserves and reflects the main relation.
- [Testing conjugacy by evaluating one minimal polynomial](integral-root-test.md) — tests the relation by evaluating one minimal polynomial under the stated integrality assumptions.
- [Conjugacy and automorphism orbits in a normal extension](orbits-in-a-normal-extension.md) — identifies the relation with membership in an automorphism orbit in the normal-extension setting.
- [When a separable element has a different conjugate in the same field](detecting-a-distinct-conjugate.md) — detects when the conjugacy class of a separable element contains a second element.
- [Classes of field elements with the same minimal polynomial](conjugacy-classes.md) — packages elements identified by the main relation into a single class.
- [The roots in an algebraic extension are the elements of the conjugate class](class-as-a-root-set.md) — describes the carrier of a conjugacy class as a set of roots in the extension.
- [The multiset of roots in a separable extension](roots-counted-with-multiplicity.md) — compares conjugacy classes with root multisets in the separable setting.
- [Factoring the minimal polynomial over a conjugate class](product-over-a-conjugate-class.md) — uses the elements of a conjugacy class to factor a minimal polynomial.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), only for finite Galois extensions: the automorphism orbit, the distinct roots and their product.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the minimal-polynomial convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Basic.lean#L32-L43), [the conjugacy predicate and automorphism/root criteria](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/IsConjRoot.lean), and [conjugate classes and their roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/ConjRootClass.lean), for the precise distinctions of generality made on the articles.
