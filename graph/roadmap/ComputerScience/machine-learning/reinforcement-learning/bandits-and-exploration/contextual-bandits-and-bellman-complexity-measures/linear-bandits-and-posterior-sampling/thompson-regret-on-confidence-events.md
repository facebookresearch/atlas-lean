# One-round regret on the Thompson confidence events

Run Gaussian Thompson sampling with a fixed scale in a contextual bandit with shared parameter $\mu$.
Let $1\le t\le T$, let $a^*(t)$ maximize the true mean and let $a(t)$ maximize the sampled score.
If both confidence events $E^\mu(t)$ and $E^\theta(t)$ hold, then the gap of the chosen arm satisfies

$$
\Delta_{a(t)}(t)\le g(T)\bigl(s_{t,a^*(t)}+s_{t,a(t)}\bigr),
$$

where $s_{t,i}$ is the width of arm $i$ and $g(T)$ is the sum of the two width multipliers.

## Depends on

- [Contextual bandits with a shared linear payoff parameter](shared-parameter-contextual-bandit.md)
- [Gaussian Thompson sampling with a fixed scale](fixed-scale-gaussian-thompson-sampling.md)
- [Confidence events and saturated arms for fixed-scale Thompson sampling](thompson-confidence-and-saturation.md)

## Proof depends on

None.

## Sources

- S. Agrawal and N. Goyal, [*Thompson Sampling for Contextual Bandits with Linear Payoffs*](https://proceedings.mlr.press/v28/agrawal13.pdf), ICML 2013, PMLR 28(3), §3.2, proof of Lemma 4 (p. 133, comparison of the chosen and optimal arms on the two events).
