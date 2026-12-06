# One-symbol update of the unmarked suffix tree

Let $a$ be the next symbol after a nonempty scanned prefix $V$. Traverse the states spelling suffixes of $V$, from the full prefix down to the root, and put the auxiliary state $\bot$ after the root. The active point is the first ordinary nonleaf on this path. The end point is the first position on the path with an $a$-transition in the old trie, allowing the auxiliary transition. Extending the preceding leaves and creating an $a$-transition from each position between the active point (included) and the end point (excluded) yields the unmarked tree for $Va$. The active point for the next phase is the position obtained by following one symbol $a$ from the end point; if the end point was $\bot$, it is the root.

The suffix-trie update adds exactly the missing transitions before the end point. At an old leaf, extension is implemented by a shared right endpoint for the incoming edge labels: advancing it by one extends all such labels. From an old nonleaf requiring a new transition, split its edge if the position was implicit, and add the new leaf edge. The update follows suffix links through these positions; a newly explicit branching state's link targets the state for its label with the first symbol dropped. The longest suffix of $Va$ already occurring in $V$ is obtained by taking the first old $a$-transition on this path, since deleting its last symbol gives a suffix of $V$. This is the longest repeated suffix at the new active point. If $(s,[k,i-1])$ represents the ordinary end point before processing symbol $i$, $(s,[k,i])$ represents that next active point; canonizing it restores a closest explicit ancestor. On the empty prefix, the first symbol creates a single edge from the root to a leaf and leaves the root as the next active point.

## Depends on

- [Unmarked compressed suffix tree](unmarked-compressed-suffix-tree.md)

## Proof depends on

- [Output-sensitive online construction of the suffix trie](suffix-trie-online-output-sensitive.md): suffix links visit exactly the suffix states that require a new transition, before the first old transition.

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Section 4, Lemmas 1 and 2 and the procedures `update` and `canonize`. <https://doi.org/10.1007/BF01206331>
