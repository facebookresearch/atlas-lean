# The first Frobenius solution at a regular singular point

Let $p,q$ be holomorphic on $0<|z|<\rho$ with $zp(z)=\sum_{k\ge0}p_kz^k$ and $z^2q(z)=\sum_{k\ge0}q_kz^k$ holomorphic on $|z|<\rho$, so that $0$ is a [regular singular point](../fuchs-pole-condition-for-a-scalar-equation.md) of $y''+py'+qy=0$. Let $\alpha_1$ be the [characteristic exponent](../indicial-equation-and-characteristic-exponents.md) with the larger real part and let $h_j$ be the coefficients of [the geometric bound](geometric-bound-for-the-frobenius-coefficients.md), so that $h(z)=\sum_{j\ge0}h_jz^j$ is holomorphic on $|z|<\rho$ with $h(0)=1$. Then

$$
y_1(z)=z^{\alpha_1}h(z),
$$

with the principal branch of $z^{\alpha_1}$, solves $y''+py'+qy=0$ on the slit disc $0<|z|<\rho$, $z\notin(-\infty,0]$.

In the pinned Mathlib, `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm` is the Cauchy product of two absolutely convergent series.

## Depends on

- [Regular singular point of a second-order linear equation](../fuchs-pole-condition-for-a-scalar-equation.md)
- [Indicial equation and characteristic exponents of a second-order equation](../indicial-equation-and-characteristic-exponents.md)
- [Geometric bound for the Frobenius coefficients](geometric-bound-for-the-frobenius-coefficients.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.2, (4.31)–(4.39), p. 118 (the ansatz, the comparison of coefficients and the choice $\alpha=\alpha_1$), and the proof of Theorem 4.5, p. 120 (convergence of the series).
