# Generalized virtual values bound the profit of a screening mechanism

In a screening problem $(\Theta, X, u, \pi)$ of [joint screening with known marginals](joint-screening-with-known-marginals.md) with $\Theta$ and $X$ finite and $\pi(\theta) > 0$ for all $\theta$, let $R^\ast$ be the optimal expected payment. For nonnegative numbers $\lambda[\theta \to \hat\theta]$ ($\theta \ne \hat\theta$, with $\lambda[\theta \to \theta] = 0$) and $\kappa[\theta]$ satisfying the *flow conservation equations*

$$
\sum_{\hat\theta} \lambda[\hat\theta \to \theta] - \sum_{\hat\theta} \lambda[\theta \to \hat\theta] + \kappa[\theta] = \pi(\theta) \quad \text{for each } \theta,
$$

define the *generalized virtual value*

$$
\bar u(a, \theta) = u(a, \theta) - \sum_{\hat\theta} \frac{\lambda[\theta \to \hat\theta]}{\pi(\theta)}(u(a, \hat\theta) - u(a, \theta))
$$

for $a \in X$, extended to $\Delta(X)$ by expectation, and $\bar u_{\max}(\theta) = \max_a \bar u(a, \theta)$. Then:

1. every mechanism $(x, t)$ satisfies

    $$
    \sum_\theta \pi(\theta)t(\theta) \le \sum_\theta \pi(\theta)E\bar u(x(\theta), \theta) \le \sum_\theta \pi(\theta)\bar u_{\max}(\theta);
    $$

2. there are such numbers for which, moreover, $\sum_\theta \pi(\theta)\bar u_{\max}(\theta) \le R^\ast$, so that every optimal mechanism satisfies the whole chain with equality.

## Proof sketch

For 1, by (IC) and (IR),

$$
\sum_\theta \pi(\theta)t(\theta) \le \sum_\theta \Big(\pi(\theta)t(\theta) + \sum_{\hat\theta}\lambda[\hat\theta \to \theta]\big((Eu(x(\theta), \theta) - t(\theta)) - (Eu(x(\hat\theta), \theta) - t(\hat\theta))\big) + \kappa[\theta](Eu(x(\theta), \theta) - t(\theta))\Big).
$$

On the right, the coefficient of $t(\theta)$ is

$$
\pi(\theta) - \sum_{\hat\theta}\lambda[\hat\theta \to \theta] + \sum_{\hat\theta}\lambda[\theta \to \hat\theta] - \kappa[\theta] = 0
$$

by flow conservation, and the terms in $x(\theta)$ are

$$
(\sum_{\hat\theta}\lambda[\hat\theta \to \theta] + \kappa[\theta])Eu(x(\theta), \theta) - \sum_{\hat\theta}\lambda[\theta \to \hat\theta]Eu(x(\theta), \hat\theta),
$$

which by flow conservation equals $\pi(\theta)E\bar u(x(\theta), \theta)$. The second inequality holds pointwise. The proof above covers item 1.

## Depends on

- [Joint screening with known marginals](joint-screening-with-known-marginals.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, the flow conservation equations (4.7), the generalized virtual values (4.9), the chain (4.10) and Lemma 4.1. For item 2 the source takes the multipliers to be an optimal solution of the dual of the linear program for the optimal mechanism.
