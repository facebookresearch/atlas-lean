# Pittel's central limit theorem for the Daley–Kendall rumour

The number of people who never hear a rumour in the Daley–Kendall and Maki–Thompson models is asymptotically normal: centered at $\theta n$ with $\theta\approx 0.203$ and scaled by $\sqrt{n}$, it converges to a Gaussian law with an explicit variance.

Let $X_n$ be the final number of ignorants in the Maki–Thompson rumour process on a population of size $n$ with one initial spreader, and let $\theta\in(0,1)$ solve $\theta=e^{-2(1-\theta)}$.

**Theorem (Pittel, 1990).** Under the hypotheses above, there is an explicit constant $\sigma^2>0$ such that

$$
\frac{X_n-\theta n}{\sqrt{n}}\xrightarrow{\ d\ }\mathcal{N}(0,\sigma^2)\qquad(n\to\infty).
$$

The variance is obtained from a diffusion approximation of the embedded chain linearized along its deterministic trajectory.

## Depends on

None.

## Proof depends on

- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Embedded jump chain of the rumour process and its fluid limit.
2. Diffusion approximation of fluctuations and the linear stochastic differential equation along the fluid path.
3. Central limit theorem for the final ignorant count and the variance computation.

## Sources

- [B. Pittel, *On a Daley-Kendall model of random rumours*, Journal of Applied Probability 27 (1990), 14-27](https://doi.org/10.2307/3214592)
