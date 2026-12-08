# Hall-matching and colored Cayley-graph characterization of paradoxical decompositions

A group $G$ admits a $k$-paradoxical decomposition with translating sets $S_1, \dots, S_k$ if and only if the colored Cayley graph $\mathrm{Cay}(G, (S_1, \dots, S_k))$ contains a spanning evenly colored $k$-subgraph, which holds whenever finite subsets satisfy the $k$-expansion Hall inequality.

**Theorem (Ershov–Golan–Sapir, 2015).** Let $G$ be a group, let $k \ge 2$ be an integer, and let $S_1, \dots, S_k \subseteq G$ be finite subsets. Form the $k$-colored oriented Cayley graph $\Gamma = \mathrm{Cay}(G, (S_1, \dots, S_k))$ with vertex set $G$ and color-$i$ directed edges $(g, g s)$ for each $g \in G$ and $s \in S_i$.

1. $G$ admits a $k$-paradoxical decomposition with translating sets $S_1, \dots, S_k$ if and only if $\Gamma$ contains a spanning **evenly colored $k$-subgraph** (every vertex has at most one outgoing edge in total across all colors and exactly one incoming edge of each color $1, \dots, k$).
2. Writing $V^{-,i}_\Gamma(A) = A S_i^{-1}$ for the color-$i$ in-neighborhood of $A$, such a spanning evenly colored $k$-subgraph exists if for all finite subsets $A_1, \dots, A_k \subseteq G$,

    $$
    \left|\bigcup_{i=1}^k A_i S_i^{-1}\right| \ge \sum_{i=1}^k |A_i|.
    $$

**Proof outline** (Ershov–Golan–Sapir, proofs of Lemma 2.5 and Theorem 2.6). Given a spanning evenly colored $k$-subgraph $\Gamma'$, define $P_{i,j} = \{g \in G \mid (g, g g_{i,j}) \in E_i(\Gamma')\}$. Because every vertex has out-degree at most $1$ in total, the sets $P_{i,j}$ are pairwise disjoint; because every vertex has exactly one incoming edge of color $i$, $G = \bigsqcup_{j=1}^{n_i} P_{i,j} g_{i,j}$ for each $i$. Conversely, given a $k$-paradoxical decomposition, shrinking pieces within each color $i$ makes the union $G = \bigsqcup_{j=1}^{n_i} P_{i,j} g_{i,j}$ disjoint, and the edges $(g, g g_{i,j})$ for $g \in P_{i,j}$ form a spanning evenly colored $k$-subgraph. The combinatorial criterion (2) follows from the locally finite infinite version of Hall's marriage theorem applied to the bipartite graph between $G$ and $G \times \{1, \dots, k\}$ with edges connecting $v \in G$ to $(v s, i)$ for $s \in S_i$.

## Depends on

- [k-paradoxical decomposition and the Tarski number of a group](k-paradoxical-decomposition-and-tarski-number.md)

## Proof depends on

- [k-paradoxical decomposition and the Tarski number of a group](k-paradoxical-decomposition-and-tarski-number.md)

## Sources

- Mikhail Ershov, Gili Golan, and Mark Sapir, *The Tarski numbers of groups*, Adv. Math. 284 (2015), 21–53, [DOI 10.1016/j.aim.2015.07.010](https://doi.org/10.1016/j.aim.2015.07.010); [arXiv:1401.2202v4](https://arxiv.org/abs/1401.2202v4), Section 2.1, Definitions 2.3–2.4, Lemma 2.5, and Theorem 2.6.
- Tullio Ceccherini-Silberstein and Michel Coornaert, *Cellular Automata and Groups*, Springer Monographs in Mathematics, Springer (2010), [DOI 10.1007/978-3-642-14034-1](https://doi.org/10.1007/978-3-642-14034-1), Chapter 4, Section 4.9.
