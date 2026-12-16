# Euler's limit for the gamma function

Let $\Gamma$ be the complex gamma function, with $\Gamma(s)=0$ at its poles $s=0,-1,-2,\dots$. For every $s\in\mathbb C$,

$$\Gamma(s)=\lim_{n\to\infty}\frac{n^{s}\,n!}{s(s+1)\cdots(s+n)},$$

the limit taken along the natural numbers, where $n^{s}=\exp(s\log n)$ with the real logarithm for $n\ge1$, and a quotient whose denominator vanishes is read as $0$. At a pole $s=-m$, both sides are then $0$: every term with $n\ge m$ is $0$.

## Remarks

DLMF 5.8.1 states the limit away from the poles.

## Sources

- Mathlib, [`Complex.GammaSeq_tendsto_Gamma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L335 "Complex.GammaSeq_tendsto_Gamma").
