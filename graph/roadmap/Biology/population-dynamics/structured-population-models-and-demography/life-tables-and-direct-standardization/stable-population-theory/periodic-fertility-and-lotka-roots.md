# Periodic fertility and tied Lotka roots in discrete time

Let $k(n)\ge 0$ be the expected number of daughters born to an individual at integer age $n\ge 1$, with $0<\sum_{n\ge 1}k(n)<\infty$. Set $k(0)=0$. For nonzero $z\in\mathbb C$ where the series converges absolutely, write

$$
K(z)=\sum_{n=1}^\infty k(n)z^{-n}.
$$

Suppose $\rho>0$ satisfies $K(\rho)=1$. The fertility schedule is **periodic with period $p$** if $p$ is an integer greater than one and $k(n)=0$ whenever $p$ does not divide $n$.

For such a schedule, every $\zeta\in\mathbb C$ with $\zeta^p=1$ gives a root $\rho\zeta$ of $K(z)=1$ with $|\rho\zeta|=\rho$. For $\zeta\ne 1$ this root differs from $\rho$: the positive growth factor does not strictly dominate the other roots in modulus.

## Depends on

- [One-sided $z$-transform](../../../../../Analysis/harmonic-analysis/integral-transforms/bilateral-z-transform/z-transform-one-sided.md)
- [Region of absolute convergence of the one-sided transform](../../../../../Analysis/harmonic-analysis/integral-transforms/bilateral-z-transform/one-sided-roc.md)

## Proof depends on

- [Equal moduli give the same convergence test](../../../../../Analysis/harmonic-analysis/integral-transforms/bilateral-z-transform/mem-roc-iff-of-norm-eq.md)
- [Series formula for the one-sided transform](../../../../../Analysis/harmonic-analysis/integral-transforms/bilateral-z-transform/z-transform-one-sided-eq-tsum.md)

## Sources

- B. Boldin, O. Diekmann and J. A. J. Metz, *Population growth in discrete time: a renewal equation oriented survey*, [arXiv:2306.09193v2](https://arxiv.org/abs/2306.09193v2) (2023), §2.1, pp. 4–5, A1–A2, (2.4) and the paragraph immediately before A3. The authors record acceptance by the *Journal of Difference Equations and Applications* on p. 1 of this version.
