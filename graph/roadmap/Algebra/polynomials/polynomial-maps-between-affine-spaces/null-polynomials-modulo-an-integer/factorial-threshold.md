# Least degree of a monic null polynomial

Fix an integer $n\geq2$ and write $R=\mathbb Z/n\mathbb Z$. Define $s(n)$ to be the least positive integer $k$ such that $n\mid k!$. The least degree of a monic null polynomial in $R[X]$ is $s(n)$. One monic polynomial attaining this degree is

$$\prod_{i=1}^{s(n)}(X+i).$$

Equivalently, $s(n)$ is the least positive $m$ for which $a\mapsto a^m$ on $R$ is represented by a polynomial of degree less than $m$. The minimum in this statement concerns **monic** polynomials.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Explicit formula for Stirling numbers of the second kind](../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-second-kind/stirling-second-mul-factorial-eq-sum.md)

## Expansion

The upper bound needs the divisibility of a product of consecutive integers by the factorial of its length. The reverse bound uses the alternating power sum in equation (3) to isolate the leading coefficient.

## Related results

- [Binomial polynomials form an integral basis in one variable](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-polynomial-basis.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §1, equations (1)–(2), p. 3; §2.1, Theorem 2, pp. 4–5, including its explicit monic witness.
