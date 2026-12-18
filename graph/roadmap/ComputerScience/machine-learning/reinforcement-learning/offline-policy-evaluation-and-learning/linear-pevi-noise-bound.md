# Simultaneous noise bound for pessimistic value iteration

Let $\mathcal D$ consist of $K$ trajectories compliant with the linear MDP of Jin, Yang and Wang. Take measurable features and run the ridge updates with $\lambda=1$. For $0<\xi<1$ take

$$
\beta=c\,dH\sqrt{\log(2dHK/\xi)},
$$

where $c$ is a sufficiently large absolute constant and $\log$ is natural. Use the residual sum $Z_h(\widehat V_{h+1})$ from the backup error decomposition below, evaluated at the next value estimate from these same trajectories.

There is a data event of probability at least $1-\xi$ on which, simultaneously for all stages $h\in\{1,\ldots,H\}$ and all state and action pairs $(x,a)$,

$$
\left|\phi(x,a)^\top\Lambda_h^{-1}Z_h(\widehat V_{h+1})\right|
\le \frac{\beta}{2}\|\phi(x,a)\|_{\Lambda_h^{-1}}.
$$

## Depends on

- [Linear MDP with an integral bound on the transition measures](linear-mdp-for-offline-learning.md)
- [Pessimistic value iteration](pessimistic-value-iteration.md)
- [Ridge updates for pessimistic value iteration in linear MDPs](linear-pevi-algorithm.md)
- [Regularization and noise in a pessimistic Bellman backup](linear-pevi-backup-error.md)

## Proof depends on

- [Norm of the fitted weight in pessimistic value iteration](linear-pevi-fitted-weight-bound.md)
- [Concentration of the Bellman residual for a fixed value function](linear-pevi-fixed-value-concentration.md)
- [Covering number of clipped pessimistic value functions](linear-pevi-covering-number.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, Assumption 2.2, Definition 4.3 and Algorithm 2; [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.2, (E.7) to (E.9), (E.19) to (E.25).
