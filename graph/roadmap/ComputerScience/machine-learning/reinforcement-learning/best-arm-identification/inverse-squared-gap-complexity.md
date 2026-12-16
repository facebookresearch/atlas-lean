# Inverse-squared-gap complexity of best-arm identification

Let $K \ge 2$ and consider a [stochastic bandit](../multi-armed-bandits/canonical-bandit-model/stochastic-bandit.md) with
$K$ arms whose [means](../multi-armed-bandits/canonical-bandit-model/mean.md) $\mu_1, \dots, \mu_K$ have a unique largest
one: some arm $i^*$ has $\mu_{i^*} = \mu^* = \max_i \mu_i$ and $\mu_i < \mu^*$ for every $i \ne i^*$. Let
$\Delta_i = \mu^* - \mu_i$ for $i \ne i^*$, and let $\Delta_{i^*} = \min_{i \ne i^*} \Delta_i$ be the smallest of these gaps,
so that $\Delta_i > 0$ for every arm $i$. The complexity is

$$
H_1 = \sum_{i=1}^{K} \frac{1}{\Delta_i^2}.
$$

## Depends on

- [Stochastic k-armed bandit](../multi-armed-bandits/canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../multi-armed-bandits/canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../multi-armed-bandits/canonical-bandit-model/max-mean.md)

## Proof depends on

None. This page is a definition.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, "Best arm identification in multi-armed bandits", in *COLT 2010, the 23rd Conference on Learning Theory*, Haifa, 2010; the version read is the authors' copy, whose pages are used here, <http://sbubeck.com/COLT10_ABM.pdf>: Section 2, the unique optimal arm $i^*$, the gaps $\Delta_i$ and the convention for $\Delta_{i^*}$ (p. 2), and the definition of $H_1$ (p. 3).
