# Entire scalar Helmholtz propagation from a plane

Let $A,B:\mathbb C^2\to\mathbb C$ be entire, meaning holomorphic on all of $\mathbb C^2$.
Let $\lambda\in\mathbb R$, possibly zero. In complex coordinates $(x,y,z)$ write
$\partial_x,\partial_y,\partial_z$ for the complex derivatives in one coordinate with
the others fixed, and put $\Delta=\partial_x^2+\partial_y^2+\partial_z^2$.

There is a unique entire function $u:\mathbb C^3\to\mathbb C$ satisfying

$$
\begin{aligned}
\Delta u+\lambda^2 u&=0 &&\text{on }\mathbb C^3,\\
u(x,y,0)&=A(x,y) &&\text{for all }(x,y)\in\mathbb C^2,\\
\partial_z u(x,y,0)&=B(x,y) &&\text{for all }(x,y)\in\mathbb C^2.
\end{aligned}
$$

If $A$ and $B$ are real-valued on $\mathbb R^2$, then $u$ is real-valued on $\mathbb R^3$.

## Depends on

- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md) over $\mathbb C$
- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md) for the real coordinate slices

## Proof depends on

- [Holomorphy of complex coordinate derivatives](../../../complex-analysis/several-complex-variables/regularity-of-holomorphic-functions-of-several-v/holomorphy-of-complex-coordinate-derivatives.md) and [analyticity in several variables](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)
- [Cauchy's estimate for derivatives](../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md) in each horizontal coordinate
- [Power series of the exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md), [convergence of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md) and the [Weierstrass M-test](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Holomorphy of locally uniform limits in several variables](../../../complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md) and [locally uniform convergence of their derivatives](../../../complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md)
- [Taylor expansion on a disc](../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md) in the normal coordinate
- [The holomorphic Jacobian on the real coordinate slice](../../../complex-analysis/several-complex-variables/regularity-of-holomorphic-functions-of-several-v/the-holomorphic-jacobian-on-the-real-coordinate-slice.md)

## Sources

- Robert Cardona, Eva Miranda and Daniel Peralta-Salas, "Computability and Beltrami fields in Euclidean space", *Journal de Mathématiques Pures et Appliquées* 169, 2023, pp. 50–81, <https://doi.org/10.1016/j.matpur.2022.11.007>; arXiv:2111.03559v3, Section 3, pp. 8–10, equation (5) and its planar form, Theorem 9 and its proof, in particular equations (6)–(8) (not read; unverified), for the planar curl problem.

The scalar result is derived here.
