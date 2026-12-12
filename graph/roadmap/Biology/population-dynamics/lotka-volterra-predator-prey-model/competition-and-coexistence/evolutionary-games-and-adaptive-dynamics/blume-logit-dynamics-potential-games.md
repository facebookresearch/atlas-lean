# Blume's logit dynamics: Gibbs stationary distributions for potential games

Under log-linear (logit) strategy revision, a potential game's state process is reversible with Gibbs stationary distribution, which concentrates on potential maximizers as noise vanishes.

Let $G$ be a finite $n$-player game with strategy sets $S_i$ and an exact potential $\Phi : \prod_i S_i \to \mathbb{R}$, so $u_i(s_i', s_{-i}) - u_i(s_i, s_{-i}) = \Phi(s_i', s_{-i}) - \Phi(s_i, s_{-i})$. In the log-linear revision process a uniformly chosen player $i$ revises and chooses $s_i'$ with probability proportional to $\exp\bigl(\beta u_i(s_i', s_{-i})\bigr)$, $\beta > 0$.

**Theorem (Blume, 1993).** The process is reversible and its unique stationary distribution is the Gibbs measure

$$
\pi_\beta(s) = \frac{\exp\bigl(\beta\Phi(s)\bigr)}{\sum_{s'}\exp\bigl(\beta\Phi(s')\bigr)},
$$

so as $\beta \to \infty$ it concentrates on the maximizers of $\Phi$; in symmetric $2 \times 2$ coordination games the potential maximizer is the risk-dominant equilibrium.

## Depends on

None.

## Proof depends on

- [Convergence theorem for finite Markov chains](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)
- [Gibbs variational principle](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Log-linear revision processes and exact potential games.
2. Detailed balance with respect to the Gibbs measure.
3. Low-noise limit selecting potential maximizers, with the coordination-game example.

## Sources

- [L. E. Blume, *The statistical mechanics of strategic interaction*, Games Econom. Behav. 5 (1993), 387-424](https://doi.org/10.1006/game.1993.1023)
