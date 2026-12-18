# The elliptical penalty is an uncertainty quantifier

Suppose the data $\mathcal D$ are $K$ trajectories compliant with the linear MDP of Jin, Yang and Wang, with measurable features. For $0<\xi<1$ use the linear ridge updates with

$$
\lambda=1,\qquad \beta=c\,dH\sqrt{\log(2dHK/\xi)},
$$

where $\log$ is natural and $c$ is a sufficiently large absolute constant. Let $\mathcal E$ be the event that

$$
\left|\phi(x,a)^\top\widehat w_h-(\mathbb B_h\widehat V_{h+1})(x,a)\right|
\le\Gamma_h(x,a)=\beta\|\phi(x,a)\|_{\Lambda_h^{-1}}
$$

holds for every $h\in\{1,\ldots,H\}$ and every state and action pair $(x,a)$. Assume $\mathcal E$ is measurable. Then $\mathbb P_{\mathcal D}(\mathcal E)\ge 1-\xi$ under the data law: the penalties form a $\xi$-uncertainty quantifier for the fitted backups.

## Depends on

- [Linear MDP with an integral bound on the transition measures](linear-mdp-for-offline-learning.md)
- [Pessimistic value iteration](pessimistic-value-iteration.md)
- [Ridge updates for pessimistic value iteration in linear MDPs](linear-pevi-algorithm.md)

## Proof depends on

- [Regularization and noise in a pessimistic Bellman backup](linear-pevi-backup-error.md)
- [Simultaneous noise bound for pessimistic value iteration](linear-pevi-noise-bound.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, Assumption 2.2, Definitions 4.1 and 4.3, Algorithm 2 and Theorem 4.4(i); [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §C.2, Lemma C.2, and §E.2 after (E.25). See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), §5.2, Lemma 5.2.
