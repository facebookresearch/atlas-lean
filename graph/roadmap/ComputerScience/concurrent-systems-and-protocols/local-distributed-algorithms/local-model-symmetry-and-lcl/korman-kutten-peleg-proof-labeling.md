# Proof labeling schemes and the $O(\log n)$-bit scheme for spanning trees

A proof labeling scheme certifies a global property of a network: a prover labels the nodes, and each node decides from its own data and its neighbours' labels, accepting everywhere exactly on legal configurations. Korman, Kutten and Peleg introduced the model; spanning trees admit a scheme with $O(\log n)$-bit labels.

**Theorem (Korman, Kutten and Peleg, 2010).** Fix a family of configurations $(G, x)$, where $G = (V, E)$ is a connected graph with $n$ vertices carrying distinct identifiers of $O(\log n)$ bits and $x$ assigns a local input to every vertex, and let $P$ be a predicate on configurations. A *proof labeling scheme* for $P$ consists of a marker, which assigns to every configuration satisfying $P$ a label $L(v) \in \{0,1\}^*$ for each vertex, and a verifier, which every vertex $v$ evaluates in one round on its own identifier, its own input, its own label and the labels of its neighbours (but not the neighbours' identifiers or inputs), such that (completeness) on every configuration satisfying $P$, with the marker's labels, every vertex accepts, and (soundness) on every configuration violating $P$, for every assignment of labels, at least one vertex rejects. Its size is the maximum label length. Then:

1. Let the input mark a set $T \subseteq E$, each vertex knowing which of its incident edges lie in $T$, the marks being mutually consistent (both endpoints of an edge agree on whether it is in $T$; the family consists of such configurations), and let $P$ say that $T$ is a spanning tree of $G$. Labelling every vertex $v$ with the identifier of a fixed root $a$ and the distance $d_T(v, a) \in \{0, 1, \dots, n - 1\}$, a nonnegative integer, gives a proof labeling scheme of size $O(\log n)$: vertex $v$ accepts when all its neighbours carry the same root identifier as $v$, when $d = 0$ in its label exactly if its own identifier is the root identifier, and, for $v \ne a$, when the root distance decreases at exactly one $T$-neighbour of $v$ and increases at all its other $T$-neighbours.
2. Unlike one round of ordinary local checking, the model cannot verify agreement without labels: on the family of all connected graphs with at least two vertices and inputs from a set with at least two values, the inputs of different vertices varying independently, the agreement predicate, which says that all vertices hold the same input, admits no proof labeling scheme with empty labels. (On a family of single-vertex networks, or with only one possible input value, empty labels trivially suffice.)

## Expansion

For part 1, completeness is immediate from the definition of tree distance. For soundness, connectivity and the agreement test force a single root identifier, which at most one vertex can own. A vertex of minimum label distance cannot satisfy the non-root rule, which requires a $T$-neighbour with strictly smaller distance, so it must be the root, with distance $0$ and identifier equal to the root identifier; hence exactly one vertex has distance $0$. Every marked edge joins vertices with different distances, and every other vertex has exactly one marked neighbour closer to the root; following these steps strictly decreases the distance, so the marked edges contain no cycle, every vertex is connected to the unique root, and every marked edge is the unique closer-neighbour edge of its endpoint with the larger distance, so each non-root vertex contributes exactly one marked edge. Hence $T$ has $n - 1$ edges, is acyclic and connected, and is a spanning tree.

For part 2, the verifier of a vertex never sees its neighbours' inputs, so a configuration in which two adjacent vertices hold different inputs looks, at every vertex, like a legal configuration. Göös and Suomela later showed (in a stronger model where the verifier sees a constant-radius ball with identifiers) that spanning trees admit no locally checkable proof with $o(\log n)$-bit labels; since positive results for proof labeling schemes are positive results in that model, the scheme of part 1 is optimal up to a constant factor.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal model of one-round verification in which a vertex sees exactly its own identifier, input and label and its neighbours' labels, together with the encoding of a marked edge set as local inputs.
- Tree distance and the characterization of a spanning tree as an acyclic connected spanning subgraph with $n - 1$ edges.
- The indistinguishability argument for empty labels: two configurations whose local views coincide at every vertex receive the same verdicts.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Spanning tree](../../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Spanning tree](../../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Sources

- Amos Korman, Shay Kutten and David Peleg, "Proof labeling schemes", *Distributed Computing* 22(4), 2010, 215–233, [https://doi.org/10.1007/s00446-010-0095-3](https://doi.org/10.1007/s00446-010-0095-3) (the model and the spanning-tree scheme as summarized in the next source).
- Mika Göös and Jukka Suomela, "Locally Checkable Proofs in Distributed Computing", *Theory of Computing* 12, article 19, 2016, 1–33, [https://doi.org/10.4086/toc.2016.v012a019](https://doi.org/10.4086/toc.2016.v012a019) (Section 3.1 for the proof labeling scheme model and its agreement example, citing Lemma 2.3 of the previous source; Section 5.1 for the $O(\log n)$-bit spanning-tree scheme; Theorem 5.1 and Table 2 for the matching $\Omega(\log n)$ bound in the stronger model).
