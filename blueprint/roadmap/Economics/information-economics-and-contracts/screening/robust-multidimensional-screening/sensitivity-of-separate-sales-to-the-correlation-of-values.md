# Sensitivity of separate sales to the correlation of values

In the monopoly application of [separate sales for comonotonic values](separate-sales-are-optimal-for-comonotonic-values.md), with $p^{\ast g}$ the optimal price for good $g$ alone:

1. let $G = 2$, each $\Theta^g$ an interval in $(0, \infty)$, each $\pi^g$ with a continuous positive density, and each $p^{\ast g}$ in the interior of $\Theta^g$. Call a joint distribution *negatively affiliated* if it has a density $f$ with

    $$
    f(\theta \vee \theta')f(\theta \wedge \theta') \le f(\theta)f(\theta')
    $$

    for all $\theta, \theta'$. Then there are $\underline\varepsilon, \bar\varepsilon > 0$, $\underline q \in (0, 1)$ and $R' > R^\ast$ such that (a) offering good $1$ at $p^{\ast 1}$, good $2$ at $p^{\ast 2}$ and both at $p^{\ast 1} + p^{\ast 2} - \underline\varepsilon$ earns at least $R^\ast$ under every negatively affiliated $\pi \in \Pi$, and (b) drawing $\varepsilon = \underline\varepsilon$ with probability $\underline q$ and $\varepsilon = \bar\varepsilon$ with probability $1 - \underline q$ and then offering each good at $p^{\ast g}$ and both at $p^{\ast 1} + p^{\ast 2} - \varepsilon$ earns at least $R'$ under every negatively affiliated $\pi \in \Pi$;

2. if each $\Theta^g$ is finite, each $\pi^g$ has full support and each single-good problem has a unique optimal price, then there is $\pi \in \Pi$ under which selling each good separately is the unique optimal mechanism;
3. under the assumptions of 2, there is a set of joint distributions, open in $\Pi$ as a subset of $\mathbb{R}^{|\Theta|}$, under each of which no mechanism earns more than $R^\ast$.

## Depends on

- [Separate sales are optimal for comonotonic values](separate-sales-are-optimal-for-comonotonic-values.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 5, Proposition 5.1, Lemma 5.2 and Corollary 5.3. This page takes the standard definition of negative affiliation, through log-submodularity of the joint density.
