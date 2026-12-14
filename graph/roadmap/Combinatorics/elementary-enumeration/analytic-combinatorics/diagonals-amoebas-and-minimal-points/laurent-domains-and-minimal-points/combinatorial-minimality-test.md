# Combinatorial minimality test for power series

Let $n\ge1$ and let $A,H\in\mathbb C[z_1,\ldots,z_n]$ be relatively prime. Suppose that $A/H$ is given near the origin by a convergent power series, and that this series is combinatorial: its coefficients are real and all but finitely many of them are nonnegative. Then a point $w\in(\mathbb C\setminus\{0\})^n$ with $H(w)=0$ is [minimal](minimal-point-of-a-laurent-expansion.md) for this power series if and only if

$$H(t|w_1|,\ldots,t|w_n|)\ne0\qquad\text{for every }0<t<1.$$

## Depends on

- [Minimal points of a Laurent expansion](minimal-point-of-a-laurent-expansion.md)

## Proof depends on

- [Multivariate Vivanti–Pringsheim theorem](multivariate-vivanti-pringsheim.md)
- [Logarithmic segment test for minimality](log-segment-test-for-minimality.md)
- [Nonremovable singularities of a reduced rational function](singular-locus-of-reduced-rational-function.md)

## Proof outline

The multivariate Vivanti–Pringsheim theorem and the minimality test along the logarithmic segment show that $w$ is minimal if and only if no point $(t|w_1|,\ldots,t|w_n|)$ with $0<t<1$ is a singularity, and the singularities of $A/H$ are the zeros of $H$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, Corollary 6.39 (the power series case) and its proof, printed pp. 173–174. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
