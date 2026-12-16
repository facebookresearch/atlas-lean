# The value gap of an optimistic model as a linear function of the mixing weights

Use the setting and the notation of the page on the [optimistic version-space algorithm](optimistic-version-space-algorithm-for-model-ensembles.md). For every $W\in\mathcal W_0$:

1. $v_W-v^{\pi_W}=\langle W,Z_W\rangle-y_W$;
2. $\bigl|\langle W^\ast,Z_W\rangle-y_W\bigr|\le H\theta$;
3. $0\le\langle W',\zeta_W\rangle\le2H$ for every $W'\in\mathcal W_0$ and every trajectory, $0\le\eta_W\le H$ almost surely for trajectories in $M^\ast$, and the Frobenius norm of $\zeta_W$ is at most $2H\sqrt K$.

Moreover $v_{W^\ast}\ge v^\ast-H\theta$.

So if the model $M(W)$ promises much more than its policy $\pi_W$ achieves, then the linear function $\langle\,\cdot\,,Z_W\rangle-y_W$ is large at $W$ and small at $W^\ast$.

## Depends on

- [Optimistic version-space algorithm for linear combinations of base models](optimistic-version-space-algorithm-for-model-ensembles.md)
- [Linear combination of base models with feature-dependent weights](linear-combination-of-base-models.md)

## Proof depends on

- [Finite-horizon value difference as a sum of Bellman errors](../../contextual-bandits-and-bellman-complexity-measures/structural-conditions-for-exploration/episodic-bellman-error-identity.md), for the last assertion

## Expansion

First compare assertions 1 and 2 with the cited lemmas. The proof uses that $V_{W,h}(s)$ is linear in the mixing weights at $(s,\pi_W(s,h))$ if $V_{W,h+1}$ is kept fixed.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", AISTATS 2020, PMLR 108:2010–2020, in the numbering of arXiv:1910.10597v1, Appendix A, Lemmas A.1 and A.5 and Corollary A.4 (not read; unverified), for a value decomposition of this kind.
- The form given here and its proof are derived here.
