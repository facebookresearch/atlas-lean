# Gegenbauer series of the function −2(x log x + (1 − x) log(1 − x))

Let $C_m$, $m\ge0$, be the Gegenbauer polynomials of index $\frac32$: $C_0(z)=1$, $C_1(z)=3z$ and $(m+2)C_{m+2}(z)=(2m+5)z\,C_{m+1}(z)-(m+3)C_m(z)$. For $i\ge1$ and $x\in[0,1]$ put $\varphi_i(x)=x(1-x)\,C_{i-1}(1-2x)$.

1. If $i$ is odd, then $|\varphi_i(x)|\le\frac{i+1}8$ for all $x\in[0,1]$.
2. For all $x\in[0,1]$, with $0\log0=0$,

$$
\sum_{\substack{i\ge1\\i\text{ odd}}}\frac{8(2i+1)}{i^2(i+1)^2}\,\varphi_i(x)=-2\bigl(x\log x+(1-x)\log(1-x)\bigr),
$$

and the series converges absolutely and uniformly on $[0,1]$.

## Depends on

- [Three-term recurrence for Gegenbauer polynomials](gegenbauer-two-add.md)

## Proof depends on

- [Values and a bound for the Gegenbauer polynomials of index 3/2](values-and-a-bound-for-gegenbauer-polynomials-of-index-three-halves.md), for item 1 and for the values at $\pm1$
- [Gegenbauer eigenfunctions of the neutral generator without mutation](../../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/gegenbauer-eigenfunctions-without-mutation.md), for the differential equation $x(1-x)\varphi_i''=-i(i+1)\varphi_i$
- [Orthonormal normalization of shifted Jacobi polynomials](../../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md), for the orthogonality and the norms
- [Uniform polynomial approximation on a closed interval](../../../approximation-theory/polynomial-approximation-and-interpolation/weierstrass-approximation-theorem/uniform-polynomial-approximation-on-a-closed-int.md), the Weierstrass approximation theorem
- [Convergence of the shifted $p$-series](../../../sequences-and-series/convergence/shifted-p-series.md) and the [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for the absolute and uniform convergence
- The limit $x\log x\to0$ at $0$ (`Real.continuous_mul_log` in Mathlib) and integration by parts on a closed interval (`intervalIntegral.integral_mul_deriv_eq_deriv_mul` in Mathlib), for the integrals over $[\varepsilon,1-\varepsilon]$

## Expansion

The bound, proved with the function $\varphi_i^2+x(1-x)(\varphi_i')^2/(i(i+1))$, which is largest at $x=\frac12$, and the values of $C_m$ at $\pm1$ have a page of their own, listed first under Proof depends on. The second assertion compares the integrals of both sides against all polynomials. No further steps need pages.

## Sources

- M. Kimura, "Solution of a process of random genetic drift with a continuous model", *Proceedings of the National Academy of Sciences USA* 41 (1955), 144–150, <https://doi.org/10.1073/pnas.41.3.144>, for the expansions of the neutral diffusion in these polynomials, as background.
- The statement and its proof are derived here.
