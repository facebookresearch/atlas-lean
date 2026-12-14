# Strict minimality from lattice generation

Let $n\ge 1$ and let $J\in\mathbb R[z_1,\ldots,z_n]$ have nonnegative coefficients and zero constant term. Suppose the exponents with nonzero coefficients in $J$ generate $\mathbb Z^n$ as an additive group. Let $A$ be a complex polynomial relatively prime over $\mathbb C$ to $H=1-J$. For the power series of $A/H$ at the origin, the minimal points in $(\mathbb C\setminus\{0\})^n$ are exactly the points $r\in(0,\infty)^n$ with $J(r)=1$, and every one of them is strictly minimal. The convergence boundary for the power series is taken in $\mathbb C^n$ before restricting to points with no zero coordinates.

## Depends on

- [Minimal points of a Laurent expansion](minimal-point-of-a-laurent-expansion.md)
- [Log-modulus fibres](log-modulus-fibre.md)

## Proof depends on

- [Combinatorial minimality test for power series](combinatorial-minimality-test.md)
- [A positive root of 1 − J is the only root on its log-modulus fibre](positive-root-alone-on-its-fibre.md)
- [Multivariate Vivanti–Pringsheim theorem](multivariate-vivanti-pringsheim.md)
- [Nonremovable singularities of a reduced rational function](singular-locus-of-reduced-rational-function.md)
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Proof outline

Write $J(z)=\sum_k c_kz^k$ with every $c_k\ge0$. The power series of $1/H=\sum_{m\ge0}J^m$ has nonnegative coefficients. If $r\in(0,\infty)^n$ and $J(r)=1$, then $J(tr)<J(r)=1$ for $0<t<1$, so $H(tr)\ne0$ and $r$ is minimal by the combinatorial minimality test. If $w$ is a minimal point, then so is $(|w_1|,\ldots,|w_n|)$, by the multivariate Vivanti–Pringsheim theorem applied to $1/H$, and this point is a root of $H$ with positive coordinates. Under the lattice condition, such a root is the only zero of $H$ on its log-modulus fibre, so $w=(|w_1|,\ldots,|w_n|)$, and every minimal point is strictly minimal.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, Lemma 6.41(a)–(c) and proof, printed pp. 174–175. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
