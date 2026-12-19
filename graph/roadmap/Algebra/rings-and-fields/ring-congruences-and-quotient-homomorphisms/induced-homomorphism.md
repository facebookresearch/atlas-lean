# Descending a homomorphism through a congruence

Let $f:R\to S$ be a unital homomorphism of semirings, allowing nonassociative and noncommutative multiplication. Let $C$ be a congruence on $R$ contained in the equal-image relation $K_f$: every $C$-related pair has the same $f$-value. The **induced homomorphism** $\bar f:R/C\to S$ is given by $\bar f([x]_C)=f(x)$. No surjectivity of $f$ or equality $C=K_f$ is required to define it.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Exercise 6 following §6, p. 50, for factorization when one kernel is contained in another, and the proof of Theorem 6.12, p. 46, for the representative formula in the exact-kernel case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Hom.lean#L158 "RingCon.lift").
