# Quantum commuting isomorphism is equivalent to planar isomorphism

For finite simple graphs $G$ and $H$,

$$G\cong_{qc}H\quad\Longleftrightarrow\quad G\cong_{\mathcal P}H.$$

Here $G\cong_{\mathcal P}H$ means that the targets have equal homomorphism counts from every finite simple planar graph. For the pair of graphs with no vertices, interpret $\cong_{qc}$ by the projection criterion of Atserias and coauthors (Theorem 5.13), without sampling a question. For every other pair the question set is nonempty: $G\cong_{qc}H$ means that the synchronous $(G,H)$-isomorphism game has a perfect commuting-operator strategy on a possibly infinite-dimensional shared Hilbert space. A finite-dimensional tensor-product strategy is not required.

## Proof sketch

If both graphs have no vertices, take the algebra $\mathbb C$ with its usual faithful tracial state. There are no projections to choose and no row, column, or orthogonality conditions to check in Theorem 5.13. Thus the algebraic criterion holds, and the two empty targets give identical counts for every test graph. If exactly one target has no vertices, the one-vertex planar graph distinguishes the targets: $\hom(K_1,G)=|V(G)|$ and likewise for $H$. The game has no perfect strategy either, since a question from the nonempty graph requires an answer from the empty one.

It remains to consider two nonempty targets. Mančinska and Roberson identify the intertwiners of a graph’s quantum automorphism group with the span of homomorphism matrices of planar bi-labeled graphs (Theorem 6.8). A perfect strategy induces a weak isomorphism of the intertwiner spaces carrying one adjacency matrix to the other (Lemma 7.4). For a planar graph with no labels, its homomorphism matrix is a single count; the weak isomorphism preserves these counts (Lemma 7.9).

Conversely, the proof of Theorem 7.16 reduces to connected targets. Using counts from rooted planar graphs, it finds a vertex of $G$ and a vertex of $H$ in the same orbit of the quantum automorphism group of their disjoint union. For connected targets this is the criterion for quantum commuting isomorphism (Theorem 2.23).

The theorem allows loops. With simple targets, a looped test graph has zero count into both. On the game side the relation checked by the referee reduces to equality, adjacency, or distinct nonadjacency, exactly as in the simple-graph game (Remark 2.20).

## Depends on

- [Quantum commuting isomorphism of graphs](../../../QuantumInformation/quantum-foundations/undecidable-problems-for-nonlocal-games/nonlocal-games-on-graphs/quantum-commuting-isomorphism-of-graphs.md)
- [Planar isomorphism of graphs](planar-isomorphism.md)

## Proof depends on

- [Graph homomorphism count](graph-homomorphism-count.md)
- [A graph with a loop has no homomorphism to a simple graph](looped-source-loopless-target.md)

## Sources

- L. Mančinska and D. E. Roberson, “Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs,” [FOCS 2020, pp. 661–672](https://doi.org/10.1109/FOCS46700.2020.00067). In [arXiv:1910.06958v2](https://arxiv.org/abs/1910.06958v2), Theorem 7.16, items (1) and (3); §2.3, Remark 2.20 and Theorem 2.23; Theorem 6.8, Lemmas 7.4 and 7.9, and the single-vertex count immediately before Lemma 7.10.
- A. Atserias, L. Mančinska, D. E. Roberson, R. Šámal, S. Severini and A. Varvitsiotis, “Quantum and non-signalling graph isomorphisms,” [*Journal of Combinatorial Theory, Series B* 136 (2019), 289–328](https://doi.org/10.1016/j.jctb.2018.11.002). See [arXiv:1611.09837v3](https://arxiv.org/abs/1611.09837v3), §1.1 and Definition 1.1 for the game and $\cong_{qc}$, and §5.4, Theorem 5.13(i)–(iii), for the projection criterion.
