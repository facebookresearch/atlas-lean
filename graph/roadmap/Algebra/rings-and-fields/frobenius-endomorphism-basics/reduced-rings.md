# Injectivity of Frobenius iterates in a reduced ring

Let $R$ be a reduced commutative ring with identity and exponential characteristic $q$. Reduced means that the only nilpotent element is zero. For every $n\geq0$, the endomorphism $x\mapsto x^{q^n}$ is injective: if $x^{q^n}=y^{q^n}$ then $x=y$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.4, p. 10, for injectivity in fields and the description of their power maps. The ring in the pinned result may have zero divisors, provided it is reduced.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [iterateFrobenius_inj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Reduced.lean#L23 "iterateFrobenius_inj").
