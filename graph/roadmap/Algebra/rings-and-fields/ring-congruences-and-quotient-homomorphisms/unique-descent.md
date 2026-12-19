# Uniqueness of a homomorphism induced on a congruence quotient

Let $R,S$ be unital semirings whose multiplications need not be associative or commutative. Let $C$ be a congruence on $R$ and $f:R\to S$ a unital semiring homomorphism with $C\subseteq K_f$, where $K_f$ relates elements with equal image. Write $q_C(x)=[x]_C$ and $\bar f([x]_C)=f(x)$. If a unital homomorphism $g:R/C\to S$ satisfies $g\circ q_C=f$, then $g=\bar f$.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Theorem 6.10, p. 45, and the first paragraph of the proof of Theorem 6.12, p. 46, where a factorization determines the values on all classes. In the formal result the congruence need only lie inside the kernel; surjectivity of $f$ is not a hypothesis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon.lift_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Hom.lean#L190 "RingCon.lift_unique").
