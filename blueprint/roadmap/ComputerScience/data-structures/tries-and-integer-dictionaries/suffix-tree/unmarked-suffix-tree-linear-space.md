# Linear space of the unmarked suffix tree

For a string $T$ of length $n>1$, the unmarked compressed suffix tree has at most $n$ leaves, at most $n-1$ branching states when the root is included by convention, and at most $2n-2$ edges between ordinary explicit states. The auxiliary state and its edges are excluded from these counts. On a word RAM with positions and references stored in words and a fixed alphabet, the tree and its backing text use $O(n+1)$ words, allowing also the empty and one-symbol strings.

Each leaf spells a different nonempty suffix: a maximal suffix-trie path cannot end short of the end of a suffix. If the root has at least two children, each internal state has at least two children, so there are at most one fewer internal states than leaves. If the root has one child, all symbols of $T$ are the same, since each distinct symbol starts a suffix. In that case the nonempty tree has just the root and one leaf. The empty tree has only the root. In each case an edge label uses two positions rather than an explicit copy of its substring. Each ordinary branching state has one suffix link and the fixed alphabet bounds the auxiliary transitions and per-state lookup storage.

## Depends on

- [Unmarked compressed suffix tree](unmarked-compressed-suffix-tree.md)
- [The word-RAM model](../../../../TheoryOfComputation/parameterized-and-fine-grained-complexity/fine-grained-and-exponential-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Section 3. <https://doi.org/10.1007/BF01206331>
