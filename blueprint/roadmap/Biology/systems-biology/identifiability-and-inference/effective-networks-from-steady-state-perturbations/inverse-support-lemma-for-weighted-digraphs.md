# Inverse support lemma for weighted digraphs

This page asks which entries of the inverse of a nonsingular square matrix can be nonzero, when the matrix is read as the weighted adjacency matrix of a directed graph. It relates the nonzero pattern of the inverse to reachability between the vertices of that graph.

**Setting.** The graph has vertices $1, \dots, n$. A directed path from $j$ to $i$ is a sequence of vertices $j = v_0, v_1, \dots, v_k = i$ with an edge $v_{t-1} \to v_t$ for each $t = 1, \dots, k$. Its length is $k$, and length $0$ (the one-vertex sequence) is allowed when $i = j$.

**Lemma (inverse support).** Let $W \in \mathbb{R}^{n\times n}$ be nonsingular and regard it as the weighted adjacency matrix of a directed graph with an edge $j \to i$ iff $W_{ij} \ne 0$. If $(W^{-1})_{ij} \ne 0$, then the graph contains a directed path from $j$ to $i$ (of length $0$ when $i = j$).

## Expansion

Suppose there is no path from $j$ to $i \ne j$. Let $J$ be the set of vertices reachable from $j$ (so $j\in J$, $i\notin J$) and $I$ its complement. No edge leaves $J$ towards $I$, so after reordering $W = \begin{pmatrix} W_J & W_{J,I}\\ 0 & W_I\end{pmatrix}$ in block form with rows and columns indexed by $(J, I)$. Since $\det W = \det W_J \det W_I$, both diagonal blocks are invertible and

$$W^{-1} = \begin{pmatrix} W_J^{-1} & -W_J^{-1}W_{J,I}W_I^{-1}\\ 0 & W_I^{-1}\end{pmatrix},$$

whose $(I, J)$ block is zero; in particular $(W^{-1})_{ij} = 0$.

## Sources

- F. Steinke, M. Seeger, K. Tsuda, "Experimental design for efficient identification of gene regulatory networks using sparse Bayesian models", BMC Systems Biology 1 (2007) 51, Methods, section "Unobserved variables", Lemma 1, <https://doi.org/10.1186/1752-0509-1-51>, PMCID PMC2233642.
