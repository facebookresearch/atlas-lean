# The Jacobson radical of a semisimple ring is zero

Let $R$ be an associative ring with identity. Suppose its left regular module is semisimple, meaning that each left ideal of $R$ has a complementary left ideal. Then $J(R)=0$: zero is the only element in the intersection of all maximal left ideals of $R$. This implication makes no assumption that $R$ is an algebra over a field.

## Sources

- Øyvind Solberg, [*Lecture Notes for MA3203 Ring Theory*](https://www.math.ntnu.no/emner/MA3203/2018v/lecture-notes-all.pdf), spring 2018, PDF of 20 April 2018, Theorem 16, pp. 25–26, in the direction from semisimplicity to zero radical. No reverse implication from zero radical alone is asserted here.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSemisimpleRing.jacobson_eq_bot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L39 "IsSemisimpleRing.jacobson_eq_bot").
