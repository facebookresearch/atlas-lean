# Right- and row-maximal CCC-biclusters as nodes

This page is about a discretized gene expression time series matrix and the generalized suffix tree of its rows, after each symbol gets its column index. It answers the question: which internal nodes of this tree match the biclusters with contiguous columns that cannot gain a row or a column on the right?

**Definitions.** Let $A$ be an $|R|\times|C|$ matrix over a finite alphabet $\Sigma$ (genes by time points, after discretization), with set of rows $R$ and set of columns $C$. A *CCC-bicluster* $A_{IJ}$ is a set of rows $I$ and a set of contiguous columns $J = \{r, r+1,\dots,s\}$ such that $A_{ij} = A_{lj}$ for all $i,l \in I$, $j \in J$. It defines the common string $S$ of the rows of $I$ on $J$. It is *row-maximal* if no row can be added. It is *right-maximal* if $S$ cannot be extended by one column on the right without changing $I$.

Replace each symbol $A_{ij}$ by the pair $(A_{ij}, j) \in \Sigma \times \{1,\dots,|C|\}$. Build the generalized suffix tree $\mathcal{T}$ of the $|R|$ transformed rows, where each row $i$ ends with its own string terminator &#36;<sub>i</sub>, so each leaf carries the terminator of the row whose suffix it spells. The *path label* of a node $v$ is the string spelled by the edge labels from the root to $v$, and the *string depth* of $v$ is the number of symbols in its path label. An *internal node* is a node that is not a leaf.

**Lemma.** Right- and row-maximal CCC-biclusters with at least two rows are in bijection with the internal nodes of $\mathcal{T}$ other than the root: the rows are the string terminators below $v$, and the columns are read off the string depth of $v$ and the column index in the first symbol of its path label.

## Expansion

Appending column indices to symbols forces any shared substring of two transformed rows to occur at the same columns, so a common path label is exactly a common expression pattern on a fixed column interval; branching at $v$ means the pattern cannot be extended to the right without losing rows.

## Sources

- Madeira SC, Oliveira AL, "A polynomial time biclustering algorithm for finding approximate expression patterns in gene expression time series", Algorithms Mol Biol (2009), Lemma 2, <https://doi.org/10.1186/1748-7188-4-8>, PMCID PMC2709627.
