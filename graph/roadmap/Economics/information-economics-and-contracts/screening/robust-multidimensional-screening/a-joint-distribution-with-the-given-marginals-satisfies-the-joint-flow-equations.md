# A joint distribution with the given marginals satisfies the joint flow equations

In [joint screening with known marginals](joint-screening-with-known-marginals.md), suppose each $\Theta^g$ and $X^g$ is finite and $\pi^g(\theta^g) > 0$ for all $\theta^g$, and let $\lambda^g[\theta^g \to \hat\theta^g]$ and $\kappa^g[\theta^g]$ be multipliers for component $g$ as in item 2 of [generalized virtual values](generalized-virtual-values-bound-the-profit-of-a-screening-mechanism.md); let $\kappa[\theta] = \prod_g \kappa^g[\theta^g]$. Then there is a full-support $\pi \in \Pi$ such that for each $\theta \in \Theta$

$$
\sum_g \sum_{\hat\theta^g} \frac{\pi(\hat\theta^g, \theta^{-g})}{\pi^g(\hat\theta^g)}\lambda^g[\hat\theta^g \to \theta^g] - \sum_g \sum_{\hat\theta^g} \frac{\pi(\theta)}{\pi^g(\theta^g)}\lambda^g[\theta^g \to \hat\theta^g] + \kappa[\theta] = \pi(\theta).
$$

## Depends on

- [Generalized virtual values bound the profit of a screening mechanism](generalized-virtual-values-bound-the-profit-of-a-screening-mechanism.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.2, equations (4.13)–(4.19) and Lemma 4.4. The source's proof takes $\pi$ to be the stationary distribution of a product of continuous-time Markov processes built from the component multipliers.
