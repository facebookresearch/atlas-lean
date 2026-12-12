# Individual sufficiency of information structures

Let $S = (T, \pi)$ and $S' = (T', \pi')$ be information structures over the same finite players and states, as in [Bayes correlated equilibrium](bayes-correlated-equilibrium.md). $S$ is *individually sufficient* for $S'$ if there is an information structure $S^* = (T^*, \pi^*)$ that is a combination of $S$ and $S'$ (signal sets $T_i^* = T_i \times T_i'$, marginals $\pi$ and $\pi'$) such that, for every player $i$, the conditional probability

$$
\Pr(t_i' \mid t_i, t_{-i}, \theta) = \frac{\sum_{t_{-i}'} \pi^*((t_i, t_{-i}), (t_i', t_{-i}') \mid \theta)}{\sum_{\tilde t_i', t_{-i}'} \pi^*((t_i, t_{-i}), (\tilde t_i', t_{-i}') \mid \theta)}
$$

does not depend on $(t_{-i}, \theta)$ whenever the denominator is nonzero.

Equivalently, each player's signal in $S'$ is a garbling of her own signal in $S$ that carries no further information about the state or about the others' signals. With one player this is Blackwell's sufficiency order on experiments.

## Depends on

- [Bayes correlated equilibrium](bayes-correlated-equilibrium.md)

## Proof depends on

None: a definition has no proof.

## Sources

- D. Bergemann and S. Morris, "Bayes correlated equilibrium and the comparison of information structures in games", *Theoretical Economics* 11(2) (2016), 487–522, <https://doi.org/10.3982/te1808>: Definition 4 (combination) and Definition 6 with the discussion following it.
