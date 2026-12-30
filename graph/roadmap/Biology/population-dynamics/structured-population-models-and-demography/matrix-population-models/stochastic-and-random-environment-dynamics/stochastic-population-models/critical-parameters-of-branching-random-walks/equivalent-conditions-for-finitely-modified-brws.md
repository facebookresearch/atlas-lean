# Equivalent conditions for finitely modified BRWs

This page asks how the global and local critical parameters of an irreducible continuous-time branching random walk can change when its breeding rates are modified on a finite set only. It also asks how the parameters of the original walk and of the modified walk can be ordered.

**Setting.** A continuous-time branching random walk (BRW) $(X, K)$ on a countable set $X$ has particles that die at rate $1$, and each particle at $x$ places offspring at $y$ at rate $\lambda k_{xy}$, where $\lambda > 0$, the $k_{xy} \ge 0$ and $\sup_{x \in X} \sum_{y \in X} k_{xy} < \infty$. It also models an epidemic in which $\lambda k_{xy}$ is the infection rate from site $x$ to site $y$. Let $\eta_t(x)$ be the number of particles at $x$ at time $t$. The BRW is irreducible if, for all $x, y \in X$, a particle at $x$ has a descendant at $y$ with positive probability. Starting from one particle at $x$, the **global critical parameter** $\lambda_w(x)$ is the infimum of the $\lambda > 0$ for which the population survives forever with positive probability. The **local critical parameter** $\lambda_s(x) \ge \lambda_w(x)$ is the infimum of the $\lambda > 0$ for which $\limsup_{t \to \infty} \eta_t(x) > 0$ with positive probability. For irreducible BRWs these do not depend on $x$, and they are written $\lambda_w$ and $\lambda_s$. The BRWs $(X,K)$ and $(X,K^*)$ differ only on a finite set when there is a finite set $A \subseteq X$ with $k_{xy} = k^*_{xy}$ for all $x \notin A$ and all $y \in X$. $\lambda^*_w$ and $\lambda^*_s$ are the global and local critical parameters of $(X,K^*)$.

**Theorem.** If $(X,K)$ and $(X,K^*)$ are irreducible and differ only on a finite set, then $\lambda^*_w < \lambda_w$, $\lambda^*_s < \lambda_w$ and $\lambda^*_w = \lambda^*_s < \lambda_w$ are equivalent; in particular, if $\min(\lambda_s, \lambda_s^*) \ge \max(\lambda_w, \lambda_w^*)$ then $\lambda_w = \lambda_w^*$.

## Depends on

- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Local modifications preserve extinction order](local-modifications-preserve-extinction-order.md)

## Sources

- Daniela Bertacchi and Fabio Zucca, "On the Critical Parameters of Branching Random Walks", *Mathematics* 13 (2025), 2962, <https://doi.org/10.3390/math13182962>. Preprint version: arXiv:2507.14676 (2025; version of 30 August 2025), Definitions 2.2–2.3 (Section 2), Corollary 3.1 (Section 3), <https://doi.org/10.48550/arXiv.2507.14676>.
