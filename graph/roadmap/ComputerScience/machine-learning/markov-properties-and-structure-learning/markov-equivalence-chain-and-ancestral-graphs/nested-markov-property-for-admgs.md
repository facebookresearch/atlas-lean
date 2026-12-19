# Nested Markov property for acyclic directed mixed graphs

Positive finite-state laws on the observed margin of a DAG with latent variables satisfy the nested Markov property of its acyclic directed mixed graph, capturing Verma equality constraints beyond ordinary conditional independence.

**Theorem (nested Markov property).** Let $G$ be an acyclic directed mixed graph on a finite set $V$ that is the latent projection of a DAG $D$ on $V\cup L$, and let $p$ be the strictly positive probability mass function on $\prod_{v\in V}\mathcal X_v$ (finite $\mathcal X_v$) of the $V$-margin of a law factorizing according to $D$. A vertex $w$ is *fixable* in a conditional ADMG with random vertices $R$ if no vertex of $R\setminus\{w\}$ is both a descendant of $w$ and in the district of $w$; fixing $w$ divides the current kernel $q(x_R\mid x_{V\setminus R})$ by $q(x_w\mid x_{\operatorname{mb}(w)})$, its conditional given the Markov blanket of $w$ in the current conditional graph, and removes edges into $w$. For every set $R$ reachable from $V$ by a sequence of fixings, the resulting kernel $q_R(x_R\mid x_{V\setminus R})$ does not depend on the valid fixing sequence, and it satisfies the global Markov property of the conditional graph $\phi_{V\setminus R}(G)$: m-separation in that graph implies the corresponding conditional independence under $q_R$, for every value of the fixed variables. The nested global Markov property, the nested ordered local Markov property and the nested factorization $q_R=\prod_{S}q_S$ over the districts $S$ of $\phi_{V\setminus R}(G)$ are equivalent for strictly positive $p$.

## Expansion

Fixing a vertex whose descendants and district meet only in itself corresponds to an intervention on that vertex in the latent DAG, so kernels obtained by fixing are identified interventional kernels and inherit the Markov property of the mutilated graph. Strict positivity makes all divisions well defined at every configuration. Order-independence of fixing is the technical heart. A good expansion adds pages for fixable vertices and the fixing operation, conditional ADMGs, reachable sets and the order-independence lemma.

## Depends on

- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [C-components of an acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/c-components.md)
- [The observed law factorizes over the c-components](../../causal-inference/factorization-of-the-observed-law-over-c-compone/observed-law-eq-prod-q-factor.md)
- [Latent projection](../../causal-inference/latent-projection-and-c-components/latent-projection.md)

## Proof depends on

- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [C-components of an acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/c-components.md)
- [The observed law factorizes over the c-components](../../causal-inference/factorization-of-the-observed-law-over-c-compone/observed-law-eq-prod-q-factor.md)
- [Latent projection](../../causal-inference/latent-projection-and-c-components/latent-projection.md)
- [Equivalence of global and ordered local Markov properties for acyclic directed mixed graphs](global-and-ordered-local-markov-properties-for-admgs.md)

## Sources

- T. S. Richardson, R. J. Evans, J. M. Robins, I. Shpitser, *Nested Markov properties for acyclic directed mixed graphs*, The Annals of Statistics 51(1):334-361, 2023. Sections 3-4 (fixing, the nested Markov properties and their equivalence). <https://doi.org/10.1214/22-AOS2253>
