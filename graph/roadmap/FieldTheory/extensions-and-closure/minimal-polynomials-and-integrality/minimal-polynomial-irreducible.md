# Irreducibility of the minimal polynomial of an algebraic element

Let $E/F$ be a field extension and $a\in E$ algebraic over $F$. Let $m_a\in F[X]$ be the monic polynomial of least degree vanishing at $a$. Then $m_a$ is irreducible in $F[X]$: it is nonconstant and cannot be factored into two polynomials of positive degree over $F$.

## Remarks

Mathlib’s [irreducibility theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Basic.lean#L271 "minpoly.irreducible") assumes integrality of the element and domain hypotheses on the coefficient ring and the algebra. The field-extension case above needs only algebraicity.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [the author’s field-theory chapter](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/fields.xml), revision `a2ee960cb1dd024b791bb745289beab69316e22f`, the theorem immediately before the definition of the minimal polynomial, `src/fields.xml` lines 335–370, irreducibility clause.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, “Algebraic and transcendental elements,” Case 2, pp. 18–19.
