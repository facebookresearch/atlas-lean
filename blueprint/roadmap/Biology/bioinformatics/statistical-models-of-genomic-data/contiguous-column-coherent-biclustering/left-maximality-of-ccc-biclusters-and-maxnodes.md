# Left-maximality of CCC-biclusters and MaxNodes

This page is about the generalized suffix tree of the rows of a discretized gene expression time series matrix, after each symbol gets its column index. It answers the question: when does the bicluster given by an internal node of this tree fail to extend by one column on the left with the same rows?

**Definitions.** Let $A$ be an $|R|\times|C|$ matrix over a finite alphabet $\Sigma$ (genes by time points, after discretization), with set of rows $R$ and set of columns $C$. A *CCC-bicluster* $A_{IJ}$ is a set of rows $I$ and a set of contiguous columns $J = \{r, r+1,\dots,s\}$ such that $A_{ij} = A_{lj}$ for all $i,l \in I$, $j \in J$. It defines the common string $S$ of the rows of $I$ on $J$. It is *left-maximal* if $S$ cannot be extended by one column on the left without changing $I$.

Replace each symbol $A_{ij}$ by the pair $(A_{ij}, j) \in \Sigma \times \{1,\dots,|C|\}$. Build the generalized suffix tree $\mathcal{T}$ of the $|R|$ transformed rows, where each row $i$ ends with its own string terminator &#36;<sub>i</sub>. The *path label* of a node is the string spelled by the edge labels from the root to it, and its *string depth* is the number of symbols in that label. An internal node $v$ other than the root gives the CCC-bicluster whose rows are the string terminators below $v$, and whose columns are read off the string depth of $v$ and the column index in the first symbol of its path label. A *suffix link* from a node $u$ to a node $v$ means that the path label of $v$ is the path label of $u$ with its first symbol removed. An internal node $v$ of $\mathcal{T}$ is a *MaxNode* if it has no incoming suffix links, or if every node $u$ with a suffix link to $v$ has fewer leaves in its subtree than $v$.

**Lemma.** Let $v$ be an internal node of $\mathcal{T}$ other than the root. Such a non-root node gives a left-maximal bicluster if and only if it is a MaxNode.

## Expansion

A suffix link from $u$ to $v$ means the label of $v$ is the label of $u$ with its first symbol removed. If such a $u$ has as many leaves as $v$, the pattern of $v$ extends one column to the left with the same rows, so $v$ is not left-maximal; if all such $u$ have fewer leaves, no left extension keeps the row set.

## Sources

- Madeira SC, Oliveira AL, "A polynomial time biclustering algorithm for finding approximate expression patterns in gene expression time series", Algorithms Mol Biol (2009), Lemma 3 (with Definition 7), <https://doi.org/10.1186/1748-7188-4-8>, PMCID PMC2709627.
