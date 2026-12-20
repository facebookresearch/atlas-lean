# Surjective coefficient maps lift every polynomial

Let $f:R\to S$ be a unital homomorphism of semirings, not necessarily commutative. Suppose $f$ is surjective. Then every polynomial $p\in S[X]$ is the coefficientwise image of some polynomial $q\in R[X]$. The conclusion is existence of a lift of the specified polynomial; a choice of inverse homomorphism $S\to R$ is not required.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (1.7), p. 4, for coefficient reduction modulo an ideal, identifying the quotient of a polynomial ring with the polynomial ring over the quotient. This is a commutative-ring case of the surjectivity statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.mem_lifts_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Lifts.lean#L88 "Polynomial.mem_lifts_of_surjective").
