# Equitable-partition reduction of mean-field SIRS

This page concerns the node-level mean-field equations of the network SIRS epidemic with vaccination. It asks when these equations can be replaced by a smaller system with one block per group of nodes, for states in which all nodes of a group have the same probabilities. The groups come from an equitable partition of the contact graph.

**Model.** On an undirected connected graph $G=(V,E)$ with $N=|V|$ nodes and adjacency matrix $A=(a_{ij})$, where $a_{ij}=1$ if nodes $i$ and $j$ are linked and $a_{ij}=0$ otherwise, the first-order (independence) closure of the Markovian network SIRS epidemic with infection rate $\beta$ per edge, recovery rate $\delta$, immunity-loss rate $\gamma$ and vaccination rate $\sigma\ge 0$ gives the node-level mean-field equations

$$\dot S_i=-\beta S_i\sum_ja_{ij}I_j+\gamma R_i-\sigma S_i,\qquad \dot I_i=\beta S_i\sum_ja_{ij}I_j-\delta I_i,\qquad \dot R_i=\delta I_i-\gamma R_i+\sigma S_i ,$$

where $S_i,I_i,R_i$ are the probabilities that node $i$ is susceptible, infected or recovered, with $S_i+I_i+R_i=1$ forward invariant. These are $3N$ equations. $\lambda_1(A)$ denotes the largest eigenvalue of $A$, which is its spectral radius, the largest absolute value of its eigenvalues.

**Equitable partitions.** A partition $\pi=\{V_1,\dots,V_n\}$ of $V$ into $n$ cells is *equitable* if for all $h,k$ there is an integer $d_{hk}$ such that every $v\in V_h$ has exactly $d_{hk}$ neighbours in $V_k$. The $n\times n$ matrix $(d_{hk})$ is the *quotient matrix*. Let $\bar S_h,\bar I_h,\bar R_h$ denote cell averages, $\bar S_h=\frac{1}{|V_h|}\sum_{i\in V_h}S_i$, and likewise for $I$ and $R$. A set is *positively invariant* if every solution that starts in it stays in it for all later times.

**Theorem.** If $\pi$ is equitable, the set

$$\tilde\Omega=\{S_i=\bar S_h,\ I_i=\bar I_h,\ R_i=\bar R_h\ \text{for all } i\in V_h,\ h=1,\dots,n\}$$

is positively invariant, and on it the $3N$ equations reduce to $3n$ equations driven by the quotient matrix $(d_{hk})$, whose spectral radius equals $\lambda_1(A)$ (a graph property of equitable partitions, stated on [Spectral radius of an equitable quotient matrix](spectral-radius-of-an-equitable-quotient-matrix.md) and not part of this result).

## Expansion

When all nodes of a cell start with equal probabilities, each node of $V_h$ sees the same weighted infected mass $\sum_kd_{hk}\bar I_k$, so the vector field preserves equality within cells. The endemic equilibrium inherits this symmetry and can be computed from the quotient system.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 4 (Stability analysis), definition of equitable partition and the invariance and reduction theorem for cell-homogeneous states, <https://doi.org/10.48550/arXiv.1912.11287>.
