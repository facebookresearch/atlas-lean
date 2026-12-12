# A quadratic with a root in its coefficient field splits

Let $F$ be a field, and let $f\in F[X]$ have natural degree exactly two. If there is an $a\in F$ with $f(a)=0$, then $f$ splits over $F$.

No assumption on the characteristic of $F$ is needed, and the two linear factors need not correspond to different roots.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), “Splitting fields,” p. 28, the observation immediately before Example 2.5 about having all but one of the roots in the field, applied in degree two.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [Field Extensions, factorization step in the proof of existence of a splitting field](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/fields.xml#L994-L1009), for removing a linear factor and the degree-one case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Splits.of_natDegree_eq_two](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L662 "Polynomial.Splits.of_natDegree_eq_two").
