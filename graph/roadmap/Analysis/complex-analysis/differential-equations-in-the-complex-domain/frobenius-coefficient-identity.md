# Coefficient identity for a scalar Frobenius solution

Consider $y''+py'+qy=0$ near $0$, and write $zp(z)=\sum_{k\ge0}p_kz^k$ and $z^2q(z)=\sum_{k\ge0}q_kz^k$ for the convergent Taylor expansions. Suppose a solution on the slit disc has the form $y(z)=z^\alpha\sum_{j\ge0}h_jz^j$, with $h_0=1$ and the series analytic at $0$; powers use the principal logarithm. With $I(t)=t(t-1)+p_0t+q_0$, its coefficients satisfy, for every $j\ge0$,

$$
I(\alpha+j)h_j=-\sum_{k=1}^{j}\big((\alpha+j-k)p_k+q_k\big)h_{j-k}.
$$

## Depends on

- [Indicial equation and characteristic exponents of a second-order equation](indicial-equation-and-characteristic-exponents.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)
- [Cauchy product formula for Taylor coefficients](../several-complex-variables/rings-of-convergent-power-series/taylor-coeff-mul.md) (one complex variable).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.2, (4.30)–(4.35), pp. 117–118.
