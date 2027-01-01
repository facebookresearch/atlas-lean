# Total variation and Wasserstein distance between singular data and its smoothed law

Let $d\ge1$ and let $q$ be a Borel probability measure on $\mathbb R^d$ with $q(N)=1$ for some Borel set $N$ of Lebesgue measure zero, for example a compact $C^1$ submanifold of dimension less than $d$.

1. If a probability measure $p$ on $\mathbb R^d$ is absolutely continuous with respect to Lebesgue measure, then the [total variation distance](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md) satisfies $\mathrm{TV}(q,p)=1$. In particular $\mathrm{TV}(q,q_t)=1$ for every $t>0$, where $q_t$ is the [forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md) started from $q$.
2. If moreover $q$ is supported in the ball of radius $R$ about the origin, then for every $t\ge0$

    $$
    W_1(q,q_t)\le W_2(q,q_t)\le\sqrt{(1-e^{-t})^2R^2+(1-e^{-2t})\,d}\le\sqrt{t^2R^2+2td}.
    $$

So stopping the backward process at a small time $t$ costs at most this much in Wasserstein distance, while no absolutely continuous output is close to $q$ in total variation. The second assertion does not use the null set $N$.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Every coupling bounds the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-le-of-is-coupling.md)
- [Monotonicity of the Wasserstein distances in the exponent](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-mono.md)
- [Score and Hessian bounds along the forward process for compactly supported data](score-bounds-for-compactly-supported-data.md), for the density of $q_t$ when $q$ has compact support; in general it is the convolution of a law with a nondegenerate Gaussian law

## Expansion

Find the locator of the corresponding step in De Bortoli's paper and compare the constants. The proof uses one coupling and the definition of total variation.

## Sources

- V. De Bortoli, *Convergence of denoising diffusion models under the manifold hypothesis*, Transactions on Machine Learning Research (2022), Section 3, <https://openreview.net/forum?id=MhK5aXo3gB> (not read; unverified), for the question of early stopping for data on a lower-dimensional set.
- Both assertions are derived here.
