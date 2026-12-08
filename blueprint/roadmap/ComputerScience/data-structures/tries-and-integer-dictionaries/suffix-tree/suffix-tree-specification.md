# Unmarked compressed suffix tree

The ordinary explicit states of `STree(T)` are
the root, the branching trie states with at least two outgoing edges, and the leaves;
every other trie state is an implicit position strictly inside some edge. Each edge is
a maximal nonempty path between consecutive explicit states, labelled by one inclusive
interval of positions in `T`, and is found by its first symbol. No final-state marks are
stored: every suffix ends either at an explicit state or strictly inside an edge.

Suffix links are stored on branching states: dropping the first symbol of a non-root
branching label gives a branching state, since both continuation symbols still occur.
The root has no ordinary tree link; its link and the edges from `⊥` are the auxiliary
suffix-trie convention. Every position has a canonical reference pair (explicit ancestor
plus interval, possibly empty); at an explicit state the remainder is empty.

The input is a list, so it is finite; neither a nonempty input nor a finite alphabet is
required. Source: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14
(1995), 249–260, §3, https://doi.org/10.1007/BF01206331.
