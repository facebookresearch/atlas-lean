# Polynomial functions and null polynomials on a residue ring

Fix an integer $n\geq2$ and write $R=\mathbb Z/n\mathbb Z$. A **polynomial function** on $R$ is a function $u:R\to R$ for which some $f\in R[X]$ satisfies $u(a)=f(a)$ at every $a\in R$. Write $G(R)$ for these functions with pointwise addition and multiplication. A **null polynomial** is a member of $R[X]$ representing the zero function. The condition is that all evaluations vanish, not that all coefficients vanish.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/quotient-ring.md)
- [Evaluation of a regular function at a point](../aeval.md)

## Proof depends on

None; this is a definition.

## Expansion

Use the evaluation map on formal polynomials and distinguish its input from the induced function.

## Related results

- [A reduced polynomial vanishing on the whole field grid is zero](https://github.com/facebookresearch/atlas-lean/blob/6d0e3ebb925930101b05a8e2d927c6bbf73aa67d/graph/roadmap/FieldTheory/finite-fields/permutation-polynomials/polynomial-functions-over-finite-fields/vanishing-test.md)
- [Integer polynomials with all values divisible by a prime power](https://github.com/facebookresearch/atlas-lean/blob/bc8b37a809b87aeb701b219a989a5bff56a592bd/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/prime-power-fixed-divisors-of-integer-polynomial/prime-power-value-ideal.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §1, p. 2, and §1.1, p. 4, for representability, pointwise operations and the distinction between polynomial and function equality.
