# Freezing transition and critical GMC bridge for maxima of 1D log-correlated fields

For a one-dimensional $\star$-scale invariant log-correlated Gaussian field, the normalized Gibbs measure $\exp(\gamma h_\varepsilon)$ undergoes a freezing transition at $\gamma_c = \sqrt{2}$, and the random Gumbel shift of the centered global maximum is governed by the total mass $\mu'(D)$ of the critical Gaussian multiplicative chaos measure.

Let $D \subset \mathbb{R}$ be a bounded open interval (or $S^1$), let $(h_\varepsilon)_{\varepsilon \in (0, 1)}$ be a 1D $\star$-scale invariant unit-coefficient log-correlated Gaussian field on $D$ with covariance $\int_\varepsilon^1 \frac{k((x - y)/u)}{u}\, du$ ($k(0) = 1$, smooth, even, positive definite, compactly supported) and critical coupling $\gamma_c = \sqrt{2}$, and let $\mu'$ denote its nondegenerate 1D critical Gaussian multiplicative chaos (derivative martingale) measure on $D$.

1. **Convergence of the centered maximum via critical GMC:** As $\varepsilon \downarrow 0$, the centered supremum of $h_\varepsilon$ over $D$ converges in distribution to a randomly shifted Gumbel law whose random shift is $\frac{1}{\sqrt{2}} \log \mu'(D)$: there exists a deterministic constant $C_* > 0$ (depending on the cutoff kernel $k$) such that for every $x \in \mathbb{R}$,

    $$
    \lim_{\varepsilon \downarrow 0} \mathbb{P}\!\left(\sup_{x' \in D} h_\varepsilon(x') - \sqrt{2}\, \log\frac{1}{\varepsilon} + \frac{3}{2\sqrt{2}} \log\log\frac{1}{\varepsilon} \le x\right) = \mathbb{E}\!\left[\exp\Bigl(-C_*\, \mu'(D)\, e^{-\sqrt{2}\, x}\Bigr)\right].
    $$

2. **Freezing transition of the Gibbs partition function:** For inverse temperature $\gamma > \sqrt{2}$ in the supercritical (glassy) phase, the normalized Gibbs weights $\exp(\gamma h_\varepsilon(x)) / \int_D \exp(\gamma h_\varepsilon(y))\, dy$ freeze onto an atomic Poisson–Dirichlet cluster measure whose point locations are sampled from the normalized critical GMC measure $\mu'(dx) / \mu'(D)$, and whose partition-function Laplace transform satisfies the freezing identity determined by $\mu'(D)$.

## Depends on

- [Critical Gaussian multiplicative chaos and the derivative martingale](critical-gaussian-multiplicative-chaos-derivative-martingale.md)
- [Existence of 1D critical Gaussian multiplicative chaos and Seneta–Heyde equivalence](critical-gmc-existence-and-seneta-heyde-equivalence.md)

## Proof depends on

- [Existence of 1D critical Gaussian multiplicative chaos and Seneta–Heyde equivalence](critical-gmc-existence-and-seneta-heyde-equivalence.md)
- [Bramson–Aïdékon convergence of the branching random walk extremum](bramson-aidekon-maximum-of-branching-random-walk.md)

## Expansion

Decompose the critical GMC and freezing bridge for 1D log-correlated Gaussian fields into two self-contained stages following Madaule (2015) and Madaule–Rhodes–Vargas (2016):

1. **Supercritical atomic chaos construction:** construct the supercritical ($\gamma > \sqrt{2}$) purely atomic multiplicative chaos measure as a $\sqrt{2}/\gamma$-stable Poisson random measure with intensity $\mu'(dx) \otimes z^{-1 - \sqrt{2}/\gamma}\, dz$ driven by the critical GMC measure $\mu'$.
2. **Extremal process and shifted Gumbel law:** pass from the Laplace functional of the supercritical Gibbs partition function (or via direct branching-random-walk comparison as in Madaule 2015) to the convergence of $\sup_{D} h_\varepsilon - \sqrt{2}\log(1/\varepsilon) + \frac{3}{2\sqrt{2}}\log\log(1/\varepsilon)$ to the randomly shifted Gumbel law with intensity $C_* \mu'(D)$.

## Sources

- T. Madaule, R. Rhodes, and V. Vargas, *Glassy phase and freezing of log-correlated Gaussian potentials*, Ann. Appl. Probab. 26 (2016), no. 2, 643–690, [DOI](https://doi.org/10.1214/14-AAP1071), Section 2, Theorem 2.2 and Theorem 2.4.
- T. Madaule, *Maximum of a log-correlated Gaussian field*, Ann. Inst. Henri Poincaré Probab. Stat. 51 (2015), no. 4, 1369–1431, [DOI](https://doi.org/10.1214/14-AIHP633), Theorem 1.1.
