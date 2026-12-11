# Starting indices from the terminated pointer-pair suffix tree

Let $T$ have length $n$ and append a fresh symbol $\#$ as an ordinary final input symbol, distinct from the end-of-input signal. In the resulting tree $\mathrm{STree}(T\#)$ after the last phase of the online algorithm every nonempty suffix of $T\#$ ends at a leaf; the empty suffix ends at the root. For a leaf whose path has length $d$ in symbols, assign the zero-based value $n+1-d$. The resulting pairs of expanded path labels and values are exactly the suffix entries of $T$ for the terminated string, after identifying $\#$ with the terminator and the old alphabet with the other symbols. This is a correspondence of keys and starting indices, independent of edge encoding or insertion order.

No nonempty suffix of $T\#$ is a proper prefix of another: each contains the fresh symbol just once, as its last symbol. Thus each such suffix is a maximal path of the suffix trie and stays a leaf under compression. Conversely every leaf spells a maximal suffix, since a path ending short of a suffix could be continued. Summing the lengths of the pointer intervals on a leaf path gives $d$. A suffix of length $d$ in a string of length $n+1$ starts at exactly $n+1-d$, so assigning that value gives the same entry for each index $0$ through $n$. This includes the one-symbol suffix consisting of the marker, even when $T$ is empty.

## Depends on

- [Unmarked compressed suffix tree](unmarked-compressed-suffix-tree.md)
- [Suffix entries of a string](suffix-entries.md): the terminated keys and their exact starting indices.

## Proof depends on

- [Ukkonen’s linear-time online suffix tree construction](ukkonen-linear-time-suffix-tree.md): treating the fresh marker as data yields the unmarked tree of the terminated string after one extra phase.
- [The stored keys of a suffix tree are its terminated suffixes](mem-suffix-tree-keys.md): the corresponding key set in the suffix-entry representation.

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Sections 2–4, especially the end-marker and starting-index discussion in Section 3. <https://doi.org/10.1007/BF01206331>
