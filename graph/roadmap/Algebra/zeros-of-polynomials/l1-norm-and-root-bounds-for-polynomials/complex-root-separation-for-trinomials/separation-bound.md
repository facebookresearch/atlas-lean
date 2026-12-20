# How close can two distinct complex roots of an integer trinomial be?

There is an absolute constant $C_6>0$ with the following property. Let $a,b,c$ be integers, let $0\le\alpha<\beta<\gamma$ be integers, and consider the nonzero trinomial

$$
f(x)=ax^\alpha+bx^\beta+cx^\gamma.
$$

Choose a real number $s\ge1$ satisfying

$$
\log\max\{|a|,|b|,|c|,\alpha,\beta,\gamma\}\le s,
$$

where $\log$ is the natural logarithm. If $z_1$ and $z_2$ are distinct complex numbers with $f(z_1)=f(z_2)=0$, then their distance satisfies

$$
|z_1-z_2|\ge \exp(-C_6s^3).
$$

The polynomial need not be squarefree. Two occurrences of the same root do not constitute a pair of distinct roots.

## Depends on

- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for the size bound on the integer data and its inverse function $\exp$ in the distance bound.
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb Z$, evaluated at complex numbers, for the trinomial and the root equation.
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the distance $|z_1-z_2|$.

## Proof depends on

- Koiran, §2, Corollary 10 (v3, p. 6), for the lower bound on the modulus of a nonzero root when comparing it with the origin. Factoring out the lowest power of $x$ and, when needed, passing to the reciprocal polynomial are the reductions used for nonzero roots.
- The Baker–Wüstholz logarithmic-form estimate as recalled by Koiran, Theorem 3 and Proposition 4 (pp. 3–4), for the lower bound at a critical point where the trinomial does not vanish (Lemmas 14–15, pp. 9–10).
- The Grace–Heawood critical-point disc, Koiran's Theorem 13 (p. 9), and the derivative estimate in the proof of Proposition 16 (pp. 10–11), for relating a nonzero critical value to the distance between the roots.
- Marden's critical-point disc for roots with multiplicities, recalled as Theorem 17 (pp. 11–12), and the spacing of distinct nonzero roots of a binomial derivative (Proposition 12, p. 8), for the multiple-root case of Theorem 18 (pp. 12–13).

## Expansion

Keep the constant uniform in the polynomial, the size bound and the pair of roots. Treat a root at the origin separately from two nonzero roots, without assuming the polynomial is squarefree.

## Related results

- [Root bound by the L1 norm](../aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md), an upper bound on one root's absolute value for a monic polynomial, not a lower bound on a pairwise distance.

## Sources

- Pascal Koiran, [*Root separation for trinomials*](https://doi.org/10.1016/j.jsc.2019.02.004), *Journal of Symbolic Computation* **95** (2019), 151–161. Locators refer to [arXiv:1709.03294v3](https://arxiv.org/abs/1709.03294v3): natural-log convention on p. 2; §4.2, Theorem 18 on p. 12 and its proof on pp. 12–13.
