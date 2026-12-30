# Existence of a best-scoring admixture graph

Let $X$ be a finite set of $n\ge 1$ labels and let $k\ge 0$ be an integer. Write $\mathcal A_k(X)$ for the isomorphism classes of rooted binary phylogenetic networks on $X$ with exactly $k$ hybrid vertices. The root has outdegree two. Parallel edges are allowed, and isomorphisms preserve leaf labels and edge multiplicities. An admixture event is a hybrid vertex.

The set $\mathcal A_k(X)$ is finite and is nonempty exactly when $n+k\ge 2$. In that case every real-valued score $F:\mathcal A_k(X)\to\mathbb R$ has a maximizer: there exists $H\in\mathcal A_k(X)$ such that

$$F(K)\le F(H)\qquad\text{for every }K\in\mathcal A_k(X).$$

The score is a function of the isomorphism class. No uniqueness or bound on search time is asserted.

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)

## Proof depends on

- [Vertex count and finiteness of general phylogenetic networks](general-phylogenetic-network-vertex-count.md)
- [Tree vertices in an admixture graph](tree-vertices-in-an-admixture-graph.md)
- [Tree lower bound for admixture graphs](tree-lower-bound-for-admixture-graphs.md)
- [When natural cardinality is positive](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/when-natural-cardinality-is-positive.md)
- [A function on a nonempty finite set attains its maximum](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md)

## Expansion

- The nonemptiness criterion for the finite set of classes, including the exceptional pair $(n,k)=(1,0)$.
- Attainment of the maximum for a score on the classes, with ties allowed.

## Sources

- The criterion and score attainment are derived here. They concern the finite search space, not a particular fitting procedure.
- R. Maier, P. Flegontov, O. Flegontova, U. Işıldak, P. Changmai and D. Reich, *On the limits of fitting complex models of population history to f-statistics*, eLife 12 (2023), e85492, pp. 1–2, 14 and 42 (not read; unverified). Background on the search problem only.
