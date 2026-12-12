# The minimal polynomial divides every polynomial vanishing at the element

Let $a$ be algebraic over a field $F$ in a field extension $E/F$. Denote its minimal polynomial over $F$ by $m_a$. If $h\in F[X]$ satisfies $h(a)=0$, then $h=m_a q$ for some $q\in F[X]$. The statement includes $h=0$.

## Remarks

The formal [divisibility statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Field.lean#L68 "minpoly.dvd") allows an element of a ring algebra over a field; it takes vanishing of the polynomial as its hypothesis.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [the author’s field-theory chapter](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/fields.xml), revision `a2ee960cb1dd024b791bb745289beab69316e22f`, `src/fields.xml` lines 335–356, divisibility clause of the theorem preceding the minimal-polynomial definition.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, “Algebraic and transcendental elements,” p. 18, Case 2.
