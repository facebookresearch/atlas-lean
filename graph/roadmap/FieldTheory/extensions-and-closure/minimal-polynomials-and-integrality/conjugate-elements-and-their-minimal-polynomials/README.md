# Conjugate elements and their minimal polynomials

Let $R$ be a commutative ring with identity and $A$ a unital $R$-algebra, not necessarily commutative. Write $m_x\in R[X]$ for the chosen minimal polynomial of $x\in A$: a monic polynomial of least degree annihilating $x$ when $x$ is integral over $R$, and the zero polynomial otherwise. The **conjugate-root relation over $R$** is defined by

$$x\sim_R y\quad\Longleftrightarrow\quad m_x=m_y.$$

No integrality assumption is part of this definition. In particular the comparison uses the same zero-polynomial convention for both arguments.

## Idea

The relation compares minimal polynomials over a specified base field. Under the stated normality and separability hypotheses it can also be read from roots or from automorphism orbits.

Related reading: [Separable extension](../../separable-and-purely-inseparable-extensions/separable-extension.md).

## Statements

- [Conjugacy by equality of minimal polynomials](equality-of-minimal-polynomials.md)
- [Injective algebra maps preserve and reflect conjugacy](transport-by-an-injective-map.md)
- [Testing conjugacy by evaluating one minimal polynomial](integral-root-test.md)
- [Conjugacy and automorphism orbits in a normal extension](orbits-in-a-normal-extension.md)
- [When a separable element has a different conjugate in the same field](detecting-a-distinct-conjugate.md)
- [Classes of field elements with the same minimal polynomial](conjugacy-classes.md)
- [The roots in an algebraic extension are the elements of the conjugate class](class-as-a-root-set.md)
- [The multiset of roots in a separable extension](roots-counted-with-multiplicity.md)
- [Factoring the minimal polynomial over a conjugate class](product-over-a-conjugate-class.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), only for finite Galois extensions: the automorphism orbit, the distinct roots and their product.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the minimal-polynomial convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Basic.lean#L32-L43), [the conjugacy predicate and automorphism/root criteria](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/IsConjRoot.lean), and [conjugate classes and their roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/ConjRootClass.lean), for the precise distinctions of generality made on the articles.
