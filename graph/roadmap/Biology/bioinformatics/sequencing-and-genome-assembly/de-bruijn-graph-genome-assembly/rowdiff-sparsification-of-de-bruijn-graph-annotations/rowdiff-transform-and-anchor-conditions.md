# RowDiff transform and its anchor conditions

**Setting.** Let $G_k = (V_k, E_k)$ be the vertex-centric de Bruijn graph of order $k$ of a finite collection of sequences, for a positive integer $k$ (vertices are $k$-mers, with an arc $(u, v)$ when the $(k-1)$-suffix of $u$ equals the $(k-1)$-prefix of $v$), and let $A \in \{0, 1\}^{|V_k| \times |L|}$ be a binary annotation matrix whose row $A_u$ marks the labels (samples, genomes) containing $k$-mer $u$. Choose one out-neighbour $\mathrm{succ}(u)$, the **RowDiff successor**, for each vertex $u$ that is not a sink; the source chooses the lexicographically largest one (Section 2.2). Given an anchor vector $a \in \{0, 1\}^{|V_k|}$, the **RowDiff transform** replaces $A$ by $A^*$ with

$$A_u^* = \begin{cases} A_u, & a_u = 1 \text{ (anchor)}, \\ A_u \oplus A_{\mathrm{succ}(u)}, & a_u = 0 \text{ and } u \text{ is not a sink}, \end{cases}$$

where $\oplus$ is element-wise XOR. A sink that is not an anchor, which the source excludes (it requires sinks to be anchors), keeps its row by convention: $A_u^* = A_u$. Starting at $u$, Algorithm 1 accumulates the XOR of the transformed rows from $u$ through the first anchor, including that anchor. It returns the accumulated row if it reaches an anchor after finitely many steps. It has no returned row if the walk reaches a non-anchor sink or never reaches an anchor.

A **RowDiff cycle** is a directed cycle $u_1 \to u_2 \to \cdots \to u_r \to u_1$ with $u_{i+1} = \mathrm{succ}(u_i)$.

## Depends on

- [Compacted de Bruijn graph and unitigs](../compacted-de-bruijn-graph-and-unitigs.md)

## Remarks

The source's claims beyond the statement above. Its Proposition 1 (Section 2.2), that Algorithm 1 halts from every vertex exactly when every sink and every RowDiff cycle holds an anchor, is stated on [RowDiff reconstruction halts everywhere iff sinks and RowDiff cycles hold anchors](../forall-dom-reconstruct-iff.md). Its Proposition 2 (Section 2.2) gives reconstruction correctness in the source's setting. The linked theorem, on [RowDiff reconstruction returns the original row whenever it halts](../eq-of-mem-reconstruct.md), states it for any run that returns a row. Its Proposition 4 (Section 2.3.1) concerns the anchor optimization, which makes an anchor of every vertex whose transformed row has more set bits than its original row: afterwards no row of the transform, now taken for the enlarged set of anchors, has more set bits than the original row. It is stated on [The RowDiff anchor optimization never makes a row denser](../hamming-norm-transform-le.md).

## Sources

- D. Danciu, M. Karasikov, H. Mustafa, A. Kahles, G. Rätsch, "Topology-based sparsification of graph annotations", Bioinformatics 37 (Supplement 1) (2021) i169–i176, Sections 2.1–2.3.1, Algorithm 1, Propositions 1, 2 and 4, <https://doi.org/10.1093/bioinformatics/btab330> (PMC8346655).
