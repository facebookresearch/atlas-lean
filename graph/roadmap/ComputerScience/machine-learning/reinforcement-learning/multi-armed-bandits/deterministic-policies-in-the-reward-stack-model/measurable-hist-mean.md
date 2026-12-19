# Measurability of the empirical means read off a history

Let $k$ and $t$ be natural
numbers, let $s \ge 0$ and let $i$ be an arm. The map that sends a history $h$ of $t$ rounds of a
$k$-armed bandit to the mean $\hat\mu_{i,s}(h)$ of the first $s$ rewards of arm $i$ read off $h$
(`histMean`), a missing reward counting as $0$ and the mean being $0$ for $s = 0$, is measurable.
Histories carry the product $\sigma$-algebra of the discrete $\sigma$-algebra on the arms and the
Borel $\sigma$-algebra on the rewards.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362. The source uses the empirical mean of each arm’s observed rewards. The result here concerns measurability of a fixed-prefix average read from a finite history, with missing entries zero. <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
