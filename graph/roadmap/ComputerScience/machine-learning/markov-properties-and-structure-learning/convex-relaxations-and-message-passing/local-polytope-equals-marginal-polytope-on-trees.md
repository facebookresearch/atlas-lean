# The local consistency polytope equals the marginal polytope exactly for forests after deleting one-state variables

Realizable node and edge marginals always satisfy the local consistency constraints; on a forest these constraints are also sufficient, while a cycle of variables with at least two states each makes the local polytope strictly larger.

**Theorem (marginal versus local polytope).** Let $G=(V,E)$ be a finite graph with finite nonempty state spaces $\mathcal X_v$. The marginal polytope $\mathbb M(G)$ is the set of vectors $\mu=(\mu_v,\mu_{uv})$ of node and edge marginals of probability distributions on $\prod_v\mathcal X_v$. The local polytope $\mathbb L(G)$ is the set of $\tau\ge0$ with $\sum_{x_v}\tau_v(x_v)=1$ for every $v$ and, for every edge $\{u,v\}$, both $\sum_{x_v}\tau_{uv}(x_u,x_v)=\tau_u(x_u)$ and $\sum_{x_u}\tau_{uv}(x_u,x_v)=\tau_v(x_v)$. Then $\mathbb M(G)\subseteq\mathbb L(G)$. Moreover $\mathbb M(G)=\mathbb L(G)$ if and only if the subgraph of $G$ induced by the vertices $v$ with $|\mathcal X_v|\ge2$ is a forest; in particular equality holds for every forest, and fails as soon as $G$ has a cycle all of whose vertices have at least two states.

## Expansion

For a forest, any $\tau\in\mathbb L(G)$ defines the distribution $\prod_v\tau_v\prod_{uv}\tau_{uv}/(\tau_u\tau_v)$, with $0/0=0$, whose node and edge marginals are $\tau$ by peeling leaves; vertices with one state are constant and can be deleted without changing either polytope. On a cycle of non-trivial variables, frustrated pseudomarginals, for example binary edges that are perfectly anti-correlated around an odd cycle or perfectly anti-correlated on one edge and correlated on the others, are locally consistent but not realizable. A good expansion adds pages for the two polytopes, the forest reconstruction formula and the frustrated-cycle counterexample.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Sources

- M. J. Wainwright, M. I. Jordan, *Graphical models, exponential families, and variational inference*, Foundations and Trends in Machine Learning 1(1-2):1-305, 2008. Proposition 4.1 (Section 4.1). <https://doi.org/10.1561/2200000001>
