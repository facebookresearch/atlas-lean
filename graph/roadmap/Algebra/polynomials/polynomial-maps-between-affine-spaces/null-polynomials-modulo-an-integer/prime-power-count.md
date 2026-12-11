# Counting polynomial functions modulo a prime power

Let $p$ be prime and $m\geq1$. Write $s(p^k)$ for the least positive $j$ with $p^k\mid j!$. The number of functions from $\mathbb Z/p^m\mathbb Z$ to itself represented by a polynomial over that same ring is

$$\Psi(p^m)=p^{\displaystyle\sum_{k=1}^{m}s(p^k)}.$$

The exponent is a sum of factorial thresholds for **all** levels $1$ through $m$, not just the threshold for the top level.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Counting polynomial functions using the factorial degrees](counting-by-degree.md)
- [Basic null polynomials from consecutive linear factors](basic-null-polynomials.md)
- [The factorial degree sequence of a modulus](factorial-degrees.md)

## Expansion

The proof counts bounded null polynomials using the exponents of $p$ in the relevant factorials, then identifies the resulting exponent with the sum of the successive thresholds.

## Related results

- [A finite generating set from factorial valuations at every exponent](https://github.com/facebookresearch/atlas-lean/blob/bc8b37a809b87aeb701b219a989a5bff56a592bd/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/prime-power-fixed-divisors-of-integer-polynomial/factorial-cutoff.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.3.1, Proposition 11(ii), p. 11, and its factorial-valuation count and equation (8), p. 12.
