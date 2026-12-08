# Spectral radius of an equitable quotient matrix

This page concerns an equitable partition of the nodes of a connected undirected graph and its quotient matrix, which counts the neighbours that a node of one cell has in each cell. It asks how the largest eigenvalue of this small matrix relates to the largest eigenvalue of the adjacency matrix of the whole graph.

**Setting.** Let $G=(V,E)$ be an undirected connected graph with $N=|V|$ nodes and adjacency matrix $A=(a_{ij})$, where $a_{ij}=1$ if nodes $i$ and $j$ are linked and $a_{ij}=0$ otherwise. The *spectral radius* of a square matrix is the largest absolute value of its eigenvalues. $\lambda_1(A)$ denotes the largest eigenvalue of $A$. Because $A$ is symmetric with nonnegative entries, $\lambda_1(A)$ is the spectral radius of $A$.

**Equitable partitions.** A partition $\pi=\{V_1,\dots,V_n\}$ of $V$ into $n$ cells is *equitable* if for all $h,k$ there is an integer $d_{hk}$ such that every $v\in V_h$ has exactly $d_{hk}$ neighbours in $V_k$. The $n\times n$ matrix $(d_{hk})$ is the *quotient matrix* of $\pi$.

**Lemma.** Let $\pi$ be an equitable partition of $V$. Then for the quotient matrix $(d_{hk})$ of $\pi$, its spectral radius equals $\lambda_1(A)$.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 4 (Stability analysis), equitable partitions subsection, <https://doi.org/10.48550/arXiv.1912.11287>.
