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

## Proof sketch

**Test functions for concentration.** For $h<H$ and target radius $\varepsilon>0$, use a minimum-cardinality supremum-norm cover of the stage $h+1$ class in (E.9) at radius $\varepsilon/2$, with $R=H\sqrt{Kd}$, $B=2\beta$ and $\lambda=1$. The fitted family consists of the measurable functions $\widehat V_{h+1}:S\to[0,H-h]$ obtained as the dataset varies. The test set contains one fixed representative from this family in each ball it meets, chosen before observing the data, not the arbitrary centres of the cover. At $h=H$ the test set is $\{0\}$, the singleton consisting of the zero function, including when $H=1$.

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

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, Assumption 2.2, Definition 4.3 and Algorithm 2; [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.2, (E.7) to (E.25), especially (E.9), (E.10) and Lemmas E.2 and E.3. The paper applies Lemma E.2 to the centres of the cover itself; the half-radius cover and the fitted representatives are added here, not taken from the paper.
