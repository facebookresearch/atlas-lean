# Identities and composition in a Segal direction

Fix a fibrant complete $N$-fold Segal space and a parallel boundary of depth $0\le i < N$. Let $D$ be the remaining $(N-i)$-fold hom object, taking $D$ to be the original space when $i=0$. Write $D_j$ for the diagram with first index $j$ and the other indices free.

The identity operation is the degeneracy $s_0:D_0\to D_1$. Composition of $(i+1)$-cells along an $i$-cell is represented by the span

$$
D_1\times^h_{D_0}D_1
\xleftarrow[\simeq]{(d_2,d_0)}D_2
\xrightarrow{d_1}D_1.
$$

The product matches the target of the first arrow to the source of the second. The left map reads the two successive edges, and the right map reads the long edge. For $a,b,c$ in the object space of $D$, use successive edges from $a$ to $b$ and $b$ to $c$, with long edge from $a$ to $c$. All the maps are maps of diagrams in the remaining directions. The Segal data encode associativity and the unit laws up to coherent homotopy, not a prescribed strict composition on vertices.

## Depends on

- [Parallel cells with a fixed boundary](parallel-cell-boundaries.md)
- [Complete multi-fold Segal model structures](../../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)

## References

- Rune Haugseng, [*Iterated spans and classical topological field theories*](https://arxiv.org/pdf/1409.0837v5#page=15), *Mathematische Zeitschrift* 289 (2018), arXiv:1409.0837v5, Definitions 3.1–3.2 and the paragraph after Definition 3.2 (pp. 14–15) for the span and units, Remarks 4.3 and 4.5 (pp. 17–18) for the iterated operations.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=21), *Algebraic & Geometric Topology* 19 (2019), Remark 2.5 and §2.2.1 (pp. 553–554) for the ordered directions, Definition 2.6 (pp. 554–555) for composition at fixed objects in the two-fold case.
