# Strict minimality from lattice generation

Let $n\ge 1$ and let $J\in\mathbb R[z_1,\ldots,z_n]$ have nonnegative coefficients and zero constant term. Suppose the exponents with nonzero coefficients in $J$ generate $\mathbb Z^n$ as an additive group. Let $A$ be a complex polynomial relatively prime over $\mathbb C$ to $H=1-J$. For the power series of $A/H$ at the origin, the minimal points in $(\mathbb C\setminus\{0\})^n$ are exactly the points $r\in(0,\infty)^n$ with $J(r)=1$, and every one of them is strictly minimal. The convergence boundary for the power series is taken in $\mathbb C^n$ before restricting to points with no zero coordinates.

## Expansion

Determine the positive part of the convergence boundary without imposing any sign condition on the numerator. Where $J(r)<1$, use the geometric expansion of $1/(1-J)$, with absolute majorant at slightly larger radii, and multiply by the finite numerator. If $J(r)>1$, a positive zero at a strictly smaller dilation prevents convergence in a neighbourhood of $r$. When $J(r)=1$, approach the nonremovable singularity from smaller radii. Finally, on the fibre over such radii, equality in the triangle inequality and the value $J(z)=1$ force each individual monomial phase to be $1$. Use generation of the full integer lattice to recover every coordinate phase.

## Depends on

- [Minimal points of a Laurent expansion](minimal-point-of-a-laurent-expansion.md)
- [Log-modulus fibres](log-modulus-fibre.md)

## Proof depends on

- [Nonremovable singularities of a reduced rational function](singular-locus-of-reduced-rational-function.md)
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, Lemma 6.41(a)–(c) and proof, printed pp. 174–175. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
