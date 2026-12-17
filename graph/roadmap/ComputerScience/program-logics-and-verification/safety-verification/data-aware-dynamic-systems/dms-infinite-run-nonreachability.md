# An MSO-FO test for nonreachability on infinite DMS runs

Let $S$ be a database-manipulating system and $p$ a nullary relation in its schema. The pair $(S,\forall x\,\neg(p@x))$ is a positive instance of universal MSO-FO model checking if and only if no infinite run of $S$ visits a database instance in which $p$ is true. Here $x$ ranges over run positions and $p@x$ asserts that $p$ is true in the instance at position $x$.

## Depends on

- [Database-manipulating systems](database-manipulating-systems.md)
- [MSO-FO model checking on infinite DMS runs](dms-mso-fo-model-checking.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, C. Aiswarya, Mohamed Faouzi Atig, Marco Montali, and Othmane Rezine, "Recency-Bounded Verification of Dynamic Database-Driven Systems", PODS (2016), doi:10.1145/2902251.2902300; arXiv:1604.03413v1, Section 4, proof of Theorem 4.1, pp. 4–5.
