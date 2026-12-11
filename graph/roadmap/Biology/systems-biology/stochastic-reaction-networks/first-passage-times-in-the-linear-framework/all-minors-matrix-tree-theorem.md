# All-Minors Matrix-Tree theorem

This page is about the minors of the Laplacian matrix of a labelled directed graph. Each minor deletes equally many rows and columns. The question is how to write such a minor in terms of the graph's spanning forests and the labels on their edges.

**Setting.** A linear-framework graph $G$ is a finite, simple, directed graph on vertices $\{1,\dots,N\}$ with positive edge labels $\ell(i \to j)$ (transition rates), connected when edge directions are ignored. Its Laplacian has entries $L(G)_{ij} = \ell(j \to i)$ for $i \ne j$ with $j \to i$, $0$ for other $i \ne j$, and $L(G)_{jj} = -\sum_k \ell(j \to k)$, so the master equation is $\dot x = L(G) x$. The weight $w(H)$ of a subgraph is the product of its edge labels, and the weight of a set of subgraphs is the sum of their weights. A **spanning forest** contains every vertex, no cycle (ignoring directions), and at most one outgoing edge per vertex; its roots are the vertices without outgoing edge. $\Phi_A(G)$ is the set of spanning forests rooted exactly at $A$, and for $\#A = \#B$, $\Phi_{B \to A}(G) \subseteq \Phi_A(G)$ consists of those in which each vertex of $B$ has a path to a distinct root in $A$. For a permutation $\pi$ of a finite set, $\operatorname{sgn}(\pi)$ is $+1$ if $\pi$ is a product of an even number of transpositions and $-1$ otherwise.

**Theorem.** For proper nonempty $A, B \subsetneq V(G)$ with $\#A = \#B = k$, listed increasingly as $a_1<\dots<a_k$ and $b_1<\dots<b_k$, and $\eta(a_i) = b_i$,

$$\det L(G)[\bar B, \bar A] = (-1)^{N - k + \sum_{a\in A} a + \sum_{b \in B} b} \sum_{F \in \Phi_{B\to A}(G)} \operatorname{sgn}(\chi_F \circ \eta)\, w(F),$$

where $L(G)[\bar B, \bar A]$ deletes the rows in $B$ and columns in $A$, and $\chi_F : B \to A$ sends each $b$ to the root it leads to in $F$, so that $\chi_F \circ \eta$ is a permutation of $A$.

## Expansion

With $A = \{i\}$, $B = \{j\}$ this is the classical Matrix-Tree theorem. Setting $A = B$ gives $\det L(G)[\bar A, \bar A] = (-1)^{N-k} w(\Phi_A(G))$.

## Sources

- K.-M. Nam, J. Gunawardena, "Algebraic formulas for first-passage times of Markov processes in the linear framework", Bulletin of Mathematical Biology 87(11) (2025) 161, <https://doi.org/10.1007/s11538-025-01524-z> (PMC12521310). Theorem 1 (Eq. 7).
