# Local proof complexity of non-bipartiteness, symmetry and non-3-colourability

In a locally checkable proof every node gets a bit string, and a constant-radius verifier must accept at all nodes of a yes-instance and reject at some node of every no-instance. Non-bipartiteness then needs $\Theta(\log n)$ bits per node, symmetry $\Theta(n^2)$, and non-$3$-colourability $\Omega(n^2/\log n)$, against the trivial $O(n^2)$.

**Theorem (Göös and Suomela, 2016).** Graphs are finite and undirected, with distinct identifiers $V(G) \subseteq \{1, 2, \dots, \mathrm{poly}(n)\}$, $n = |V(G)|$. A *proof* for $G$ is a map $P : V(G) \to \{0,1\}^*$, of size $|P| = \max_v |P(v)|$. A *local verifier* is a map $A(G, P, v) \in \{0, 1\}$ for which there is a constant $r$ with $A(G, P, v) = A(G[v, r], P[v, r], v)$, where $G[v, r]$ is the subgraph induced by the ball of radius $r$ around $v$ and $P[v,r]$ the restriction of $P$ to it. A graph property $\mathcal{P}$ (a class of graphs closed under isomorphism) admits locally checkable proofs of size $s(n)$ on a family $\mathcal{F}$ of nonempty connected graphs if some local verifier satisfies: (completeness) every $G \in \mathcal{F} \cap \mathcal{P}$, with any identifier assignment, has a proof $P$ with $|P| \le s(n)$ accepted at every node; (soundness) for every $G \in \mathcal{F} \setminus \mathcal{P}$ and every proof $P$, some node outputs $0$. Lower bounds below hold for every constant radius $r$ and identifiers from $\{1, \dots, \mathrm{poly}(n)\}$. Then:

1. Graphs of chromatic number at most $k$ admit proofs of size $\lceil \log_2 k \rceil$ (a proper $k$-colouring); in particular bipartite graphs admit $1$-bit proofs.
2. On connected graphs, non-bipartite graphs admit proofs of size $O(\log n)$ but not of size $o(\log n)$; on the family of cycles, the same $\Theta(\log n)$ holds for cycles with an odd number of nodes.
3. On connected graphs, every decidable property of graphs without additional labels admits proofs of size $O(n^2)$. (Decidability is needed: there are uncountably many isomorphism-closed properties but only countably many verifiers.)
4. On connected graphs, symmetric graphs (those with a non-identity automorphism) require proofs of size $\Omega(n^2)$, hence have local proof complexity $\Theta(n^2)$.
5. On connected graphs, graphs of chromatic number larger than $3$ require proofs of size $\Omega(n^2/\log n)$.

## Expansion

The upper bounds are constructive. A proper $k$-colouring is checked at radius $1$. For non-bipartiteness the proof roots a spanning tree at a node $a$ of an odd cycle, labels every node with the identifier of $a$ and its tree distance to $a$ (the spanning-tree scheme of Korman, Kutten and Peleg), and propagates a counter along the odd cycle that starts and ends at $a$. For an arbitrary property the proof writes down the whole graph with its identifiers in $O(n^2)$ bits; neighbours check that they hold the same description and that it matches their neighbourhoods, and each node decides the property by brute force.

The $\Omega(\log n)$ bounds use cycles: from a scheme with $o(\log n)$-bit proofs, an extremal result of Bondy and Simonovits on a bipartite compatibility graph yields short yes-instance cycles whose proof-labelled neighbourhoods can be glued into a long cycle that is a no-instance (for instance, an even number of odd cycles glued into an even cycle) and that every node still accepts. The $\Omega(n^2)$ bound for symmetry joins two asymmetric connected $k$-node graphs $G_1, G_2$, with canonical shifted identifiers, by a path into a graph on $3k$ nodes that is symmetric exactly when $G_1 \cong G_2$; since there are $2^{\Theta(k^2)}$ isomorphism classes of asymmetric connected $k$-node graphs, proofs of $o(n^2)$ bits force two classes to share the labels near the joining path, and splicing the accepted symmetric instances $G_1 \circledast G_1$ and $G_2 \circledast G_2$ gives an accepted asymmetric instance. The non-$3$-colourability bound connects subgraphs owned by Alice and Bob by $\Theta(\log n)$ wires so that the graph is non-$3$-colourable exactly when their sets are disjoint, and applies the nondeterministic communication complexity of set disjointness.

Key unstated prerequisites needed before this node is ready for formalization:

- The formal model of radius-$r$ local verifiers on identified graphs, with proofs as node labellings, and the gluing lemma that a long cycle whose radius-$r$ labelled balls all occur in accepted short cycles is accepted.
- The Bondy–Simonovits bound on the number of edges of a graph without short even cycles, applied to the compatibility graph of labelled neighbourhoods.
- Canonical forms of graphs and the fact that almost all graphs are connected and asymmetric, giving $2^{\Theta(k^2)}$ isomorphism classes of asymmetric connected $k$-node graphs, for the symmetry lower bound.
- The nondeterministic communication complexity lower bound for set disjointness and the gadget reduction for non-$3$-colourability.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Locally checkable labeling problem](../lcl-problems-and-the-locality-landscape/locally-checkable-labeling-problem.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Locally checkable labeling problem](../lcl-problems-and-the-locality-landscape/locally-checkable-labeling-problem.md)
- [Proof labeling schemes and the $O(\log n)$-bit scheme for spanning trees](korman-kutten-peleg-proof-labeling.md)

## Sources

- Mika Göös and Jukka Suomela, "Locally Checkable Proofs in Distributed Computing", *Theory of Computing* 12, article 19, 2016, 1–33, [https://doi.org/10.4086/toc.2016.v012a019](https://doi.org/10.4086/toc.2016.v012a019) (Definition 2.2 and Section 2.1 for the model; Section 2.2 for colourings; Section 5.1 and Theorem 5.1 for the $\Theta(\log n)$ results; Section 6 for the $O(n^2)$ upper bound; Theorems 6.1 and 6.4; Table 1).
