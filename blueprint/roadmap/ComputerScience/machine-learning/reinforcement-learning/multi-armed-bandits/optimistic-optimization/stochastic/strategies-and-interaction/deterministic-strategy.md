# Deterministic strategy

A [strategy](strategy.md) $(\pi_t)_{t \ge 1}$ on a measurable space $\mathcal X$ is *deterministic* when there are
measurable maps $s_t$ from the [histories](history.md) of length $t - 1$ to $\mathcal X$, $t \ge 1$, such that
$\pi_t(h)$ is the Dirac mass at $s_t(h)$ for every history $h$ of length $t - 1$. In the formal statement, rounds are
counted from $0$: the map indexed by $t$ goes from the histories of length $t$, and it is $s_{t+1}$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2, where a strategy is deterministic when each of its
  maps gives Dirac masses.
