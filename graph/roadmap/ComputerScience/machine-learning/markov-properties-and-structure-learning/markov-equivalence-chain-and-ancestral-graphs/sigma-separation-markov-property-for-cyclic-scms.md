# Sigma-separation Markov property for structural causal models with cycles

In structural causal models whose graph may contain cycles, the observational law obeys a global Markov property for sigma-separation, which coincides with d-separation on acyclic graphs.

**Theorem (sigma-separation Markov property).** Let $M$ be a simple structural causal model with endogenous variables $V$, jointly independent exogenous variables, and structural equations such that every subsystem is uniquely solvable, and let $G$ be its directed mixed graph, possibly with directed cycles. For $v\in V$ let $\operatorname{sc}(v)$ be its strongly connected component in the directed part of $G$. Let $A,B,C\subseteq V$ be pairwise disjoint. A walk $\langle v_0,e_1,v_1,\dots,e_n,v_n\rangle$ from $v_0\in A$ to $v_n\in B$ is $\sigma$-blocked by $C$ if (i) $v_0\in C$ or $v_n\in C$; or (ii) some collider $v_i$ ($0<i<n$, both $e_i$ and $e_{i+1}$ having arrowheads at $v_i$) is not an ancestor of $C$; or (iii) some non-collider $v_i\in C$ ($0<i<n$) has an incident walk edge $e_i$ or $e_{i+1}$ that is directed out of $v_i$ towards a vertex $u$ with $u\notin\operatorname{sc}(v_i)$. If every walk from $A$ to $B$ is $\sigma$-blocked by $C$, then any solution $X$ of $M$ satisfies

$$
X_A\perp\!\!\!\perp X_B\mid X_C .
$$

When $G$ is acyclic, strongly connected components are singletons and $\sigma$-separation equals d-separation; with cycles, d-separation implications can fail.

## Expansion

One constructs the acyclification of $G$, a DAG with latent variables reproducing the law of the simple cyclic model, whose d-separations among $V$ are exactly the $\sigma$-separations of $G$; the DAG global Markov property then gives the claim. Condition (iii) treats chain and fork configurations uniformly: a conditioned non-collider blocks only if the walk leaves it along an outgoing edge into a different component. A good expansion adds pages for simple SCMs, strongly connected components, acyclification and the comparison of $\sigma$- and d-separation.

## Depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Cyclic structural equation systems](../../causal-inference/cyclic-structural-equations/structural-system.md)
- [Finite recursive structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)

## Proof depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Cyclic structural equation systems](../../causal-inference/cyclic-structural-equations/structural-system.md)
- [Finite recursive structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)
- [The global Markov property](../../probabilistic-graphical-models/bayesian-networks/cond-indep-of-d-separated.md)

## Sources

- S. Bongers, P. Forre, J. Peters, J. M. Mooij, *Foundations of structural causal models with cycles and latent variables*, The Annals of Statistics 49(5):2885-2915, 2021. Section 6 (Markov properties; sigma-separation). <https://doi.org/10.1214/21-AOS2064>
- P. Forre, J. M. Mooij, *Markov properties for graphical models with cycles and latent variables*, arXiv preprint (companion technical report), 2017 (arXiv:1710.08775v1). Sections 2-4. <https://arxiv.org/abs/1710.08775v1>
