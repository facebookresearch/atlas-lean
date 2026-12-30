# Sufficient condition for no pure global survival

This page concerns an irreducible continuous-time branching random walk whose total breeding rate per site is small far away from every finite set. It asks whether such a walk can have a pure global survival phase, that is, a range of breeding parameters $\lambda$ where it survives but eventually leaves every finite set.

**Setting.** A continuous-time branching random walk (BRW) $(X, K)$ on a countable set $X$ has particles that die at rate $1$, and each particle at $x$ places offspring at $y$ at rate $\lambda k_{xy}$, where $\lambda > 0$, the $k_{xy} \ge 0$ and $\sup_{x \in X} \sum_{y \in X} k_{xy} < \infty$. Let $\eta_t(x)$ be the number of particles at $x$ at time $t$. The BRW is irreducible if, for all $x, y \in X$, a particle at $x$ has a descendant at $y$ with positive probability. Starting from one particle at $x$, the **global critical parameter** $\lambda_w$ is the infimum of the $\lambda > 0$ for which the population survives forever with positive probability. The **local critical parameter** $\lambda_s \ge \lambda_w$ is the infimum of the $\lambda > 0$ for which $\limsup_{t \to \infty} \eta_t(x) > 0$ with positive probability. For irreducible BRWs these do not depend on $x$, and $(\lambda_w, \lambda_s]$ is the **pure global survival phase** (the population survives but eventually leaves every finite set). The limit $\limsup_{x \to \infty} \sum_y k_{xy}$ is taken in the one-point compactification of $X$. It is the infimum, over finite sets $A \subseteq X$, of $\sup_{x \in X \setminus A} \sum_y k_{xy}$.

**Proposition.** If $(X,K)$ is irreducible and $\lambda_s\limsup_{x\to\infty}\sum_y k_{xy} \le 1$, then $\lambda_s = \lambda_w$.

## Depends on

- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- Theorem 3.1 of the source (Section 3), which the source cites as Theorem 4.1 of D. Bertacchi, P. Braunsteins, S. Hautphenne and F. Zucca, "Extinction probabilities in branching processes with countably many types: a general framework", *ALEA* 19 (2022), 311–338: a BRW has, from some starting point, a positive probability of survival in a set $B$ and extinction in a set $A$ if and only if, from some starting point outside $A$, it has a positive probability of survival in $B$ without ever visiting $A$.
- Extinction of a continuous-time branching process whose particles die at rate $1$ and reproduce at total rate at most $1$.

## Sources

- Daniela Bertacchi and Fabio Zucca, "On the Critical Parameters of Branching Random Walks", *Mathematics* 13 (2025), 2962, <https://doi.org/10.3390/math13182962>. Preprint version: arXiv:2507.14676 (2025; version of 30 August 2025), Definitions 2.2–2.3 (Section 2), Proposition 3.4 (Section 3), <https://doi.org/10.48550/arXiv.2507.14676>.
