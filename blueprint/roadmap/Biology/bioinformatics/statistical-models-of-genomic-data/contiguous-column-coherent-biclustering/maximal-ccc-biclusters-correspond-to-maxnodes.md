# Maximal CCC-biclusters correspond to MaxNodes

This page is about finding all maximal biclusters with contiguous columns in a discretized gene expression time series matrix. It answers the question: which nodes of the generalized suffix tree of the rows, after each symbol gets its column index, match these biclusters?

**Definitions.** Let $A$ be an $|R|\times|C|$ matrix over a finite alphabet $\Sigma$ (genes by time points, after discretization), with set of rows $R$ and set of columns $C$. A *CCC-bicluster* $A_{IJ}$ is a set of rows $I$ and a set of contiguous columns $J = \{r, r+1,\dots,s\}$ such that $A_{ij} = A_{lj}$ for all $i,l \in I$, $j \in J$. It defines the common string $S$ of the rows of $I$ on $J$. It is *row-maximal* if no row can be added, *left-* (*right-*) *maximal* if $S$ cannot be extended by one column on the left (right) without changing $I$, and *maximal* if no other CCC-bicluster properly contains it. Every maximal CCC-bicluster is row-, left- and right-maximal.

Replace each symbol $A_{ij}$ by the pair $(A_{ij}, j) \in \Sigma \times \{1,\dots,|C|\}$. Build the generalized suffix tree $\mathcal{T}$ of the $|R|$ transformed rows, where each row $i$ ends with its own string terminator &#36;<sub>i</sub>. The *path label* of a node is the string spelled by the edge labels from the root to it, and its *string depth* is the number of symbols in that label. A *suffix link* from a node $u$ to a node $v$ means that the path label of $v$ is the path label of $u$ with its first symbol removed. An internal node $v$ of $\mathcal{T}$ is a *MaxNode* if it has no incoming suffix links, or if every node $u$ with a suffix link to $v$ has fewer leaves in its subtree than $v$.

**Theorem.** The maximal CCC-biclusters with at least two rows are in bijection with non-root MaxNodes: the rows are the string terminators below the node $v$, and the columns are read off the string depth of $v$ and the column index in the first symbol of its path label.

## Expansion

Ukkonen's algorithm builds $\mathcal{T}$ in linear time, and one traversal marks the MaxNodes.

## Sources

- Madeira SC, Oliveira AL, "A polynomial time biclustering algorithm for finding approximate expression patterns in gene expression time series", Algorithms Mol Biol (2009), Theorem 1, <https://doi.org/10.1186/1748-7188-4-8>, PMCID PMC2709627.
