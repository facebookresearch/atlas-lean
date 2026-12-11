# Testing positive quotient characteristics only at primes

Let $R$ be a commutative ring with identity. Write $M_R(n)$ to mean that $R$ has characteristic zero and some proper quotient $R/I$ has characteristic exactly $n$. For any fixed assertion $P$, the following conditions are equivalent:

1. For every positive integer $n$, $M_R(n)$ implies $P$.
2. For every prime number $p$, $M_R(p)$ implies $P$.

The assertion $P$ may concern $R$, but it is independent of the parameter. The equivalence does not say that every positive quotient characteristic is prime.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00BN](https://stacks.math.columbia.edu/tag/00BN), existence of a maximal ideal in a nonzero ring, applied to a proper quotient.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00BS](https://stacks.math.columbia.edu/tag/00BS), the characterization of maximal ideals by field quotients.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, “The characteristic of a field,” pp. 8–9, Cases 1 and 2, for the characteristic of a field and its prime subfield. The field argument, not the narrower terminology for general rings in §1.4, is intended.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MixedCharZero.reduce_to_p_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L92 "MixedCharZero.reduce_to_p_prime").
