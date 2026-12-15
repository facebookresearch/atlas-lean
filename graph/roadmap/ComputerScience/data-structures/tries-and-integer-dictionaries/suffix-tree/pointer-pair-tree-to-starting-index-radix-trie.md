# From the terminated pointer-pair tree to the starting-index radix trie

Let $T$ be a list of length $n$ over an alphabet with decidable equality. Feed the symbols of $T$, tagged by `some`, and then the fresh symbol `none` as an ordinary final input symbol to the online construction. In the resulting pointer-pair tree, expand the edge intervals on the path to each leaf to obtain its key, and pair that key with the starting index $i=n+1-d$ given by its path length $d$. Enumerate the leaves once in any order, then sort the pairs by increasing $i$. The resulting list is exactly `SuffixTree.suffixEntries T`. Applying `RadixTrie.buildFrom` to that list therefore constructs `SuffixTree.suffixTree T`.

Each $i$ from $0$ to $n$ occurs at exactly one leaf, whose key is the terminated text with the first $i$ symbols dropped. The empty suffix at the root is not included; the leaf for the marker alone contributes the pair at $i=n$, also when $T$ is empty. Thus the key and index at position $i$ in the sorted list agree with the entry at position $i$ in `suffixEntries T`. The builder inserts the tail before the head, so the increasing-index list supplies the suffix-tree definition's descending order of insertion. This constructs a radix trie by rebuilding it from the ordered pairs; it does not identify its stored nodes or pointers with those of the input tree or assert that the conversion takes linear time.

## Depends on

- [Ukkonen’s linear-time online suffix tree construction](ukkonen-linear-time-suffix-tree.md): the tree after the final input symbol.
- [Starting indices from the terminated pointer-pair suffix tree](terminated-suffix-tree-starting-indices.md): the leaf labels and their indices.
- [Suffix entries of a string](suffix-entries.md): the ordered list being recovered.
- [Radix trie built from a list of key-value pairs](../radix-trie/build-from.md): the builder and its insertion order.
- [Suffix tree](suffix-tree.md): the target radix trie.

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Section 3 for the pointer-pair edge labels and the terminating marker. <https://doi.org/10.1007/BF01206331>
- The linked definitions `SuffixTree.suffixEntries`, `RadixTrie.buildFrom`, and `SuffixTree.suffixTree` specify the ordered-list conversion target.
