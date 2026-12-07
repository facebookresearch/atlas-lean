# Maximality of the global critical parameter

This page considers the class of irreducible continuous-time branching random walks that differ from one another only by their breeding rates on a finite set. It asks how large the global critical parameter can be in such a class when one member has a pure global survival phase.

**Setting.** A continuous-time branching random walk (BRW) $(X, K)$ on a countable set $X$ has particles that die at rate $1$, and each particle at $x$ places offspring at $y$ at rate $\lambda k_{xy}$, where $\lambda > 0$ and the $k_{xy} \ge 0$. It also models an epidemic in which $\lambda k_{xy}$ is the infection rate from site $x$ to site $y$. Let $\eta_t(x)$ be the number of particles at $x$ at time $t$. The BRW is irreducible if, for all $x, y \in X$, a particle at $x$ has a descendant at $y$ with positive probability. Starting from one particle at $x$, the **global critical parameter** $\lambda_w^K$ is the infimum of the $\lambda > 0$ for which the population survives forever with positive probability. The **local critical parameter** $\lambda_s^K \ge \lambda_w^K$ is the infimum of the $\lambda > 0$ for which $\limsup_{t \to \infty} \eta_t(x) > 0$ with positive probability. For irreducible BRWs these do not depend on $x$. The BRW has a **pure global survival phase** if $\lambda_w^K < \lambda_s^K$, so that for $\lambda$ in $(\lambda_w^K, \lambda_s^K]$ the population survives but eventually leaves every finite set. Call two irreducible BRWs equivalent, $K^* \in [K]$, if $k_{xy} = k^*_{xy}$ for all $x$ outside a finite set and all $y$. Write $\lambda_w, \lambda_s$ for $\lambda_w^K, \lambda_s^K$, and $\lambda^*_w$ for $\lambda_w^{K^*}$.

**Proposition.** If $\lambda_w^K < \lambda_s^K$, then $\lambda_w^{K^*} \le \lambda_w^K$ for every $K^* \in [K]$, and every $K^* \in [K]$ that still has a pure global survival phase has $\lambda_w^{K^*} = \lambda_w^K$.

Thus, within a class of finitely modified BRWs, the global critical value cannot be raised by a local change, and it is common to all members with a pure global survival phase.

**Remark.** On the homogeneous tree $\mathbb T_d$ in which every vertex has $d \ge 3$ neighbours, with $k_{xy} = 1$ on edges, $\lambda_w = 1/d < \lambda_s = 1/(2\sqrt{d-1})$ (for $d = 2$, that is $\mathbb Z$, both values equal $1/2$).

## Proof sketch

By [Equivalent conditions for finitely modified BRWs](equivalent-conditions-for-finitely-modified-brws.md), a finitely modified walk has either $\lambda^*_w = \lambda^*_s < \lambda_w$ or $\lambda^*_w \ge \lambda_w$, with equality whenever the original walk has a pure global survival phase ($\lambda_w < \lambda_s$). The epidemiological reading: locally boosting transmission on finitely many sites can create local persistence, but cannot change the threshold for global spread if a pure global survival phase remains.

## Sources

- Daniela Bertacchi and Fabio Zucca, "On the Critical Parameters of Branching Random Walks", *Mathematics* 13 (2025), 2962, <https://doi.org/10.3390/math13182962>. Preprint version: arXiv:2507.14676 (2025), Proposition 4.1 and Example 4.2 (Section 4), <https://doi.org/10.48550/arXiv.2507.14676>.
