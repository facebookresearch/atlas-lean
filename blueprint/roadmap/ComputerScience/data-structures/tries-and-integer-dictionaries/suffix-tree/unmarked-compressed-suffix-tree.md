# Unmarked compressed suffix tree

The unmarked compressed suffix tree $\mathrm{STree}(T)$ of a finite string $T$ retains the root, the states of its suffix trie with at least two outgoing trie edges, and its leaves. These are the ordinary explicit states. The other states are implicit positions along edges. A maximal nonempty path between consecutive explicit states is stored as one edge: an inclusive interval of symbol positions in $T$ spells the label of the path. The edge is found by its first symbol. No final-state marks are stored; a suffix may end either at an explicit state or inside an edge.

Suffix links are stored on branching states and at the root. Dropping the first symbol from a non-root branching state's label gives a branching state: the two distinct continuation symbols still occur after this shorter label. The root's link and the special edges from $\bot$ are the auxiliary convention of the suffix trie, not part of the ordinary tree. A reference pair for a position consists of an explicit ancestor and a substring interval spelling the remaining path, allowing an empty interval. It is canonical when the ancestor is the closest explicit ancestor, so at an explicit state the remaining path is empty.

## Expansion

Statement prerequisites:

- [Suffix trie](suffix-trie.md)

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Section 3. <https://doi.org/10.1007/BF01206331>
