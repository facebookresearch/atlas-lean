# Kenyon-Wilson formula for the dual network

A circular planar electrical network has a dual network on its dual graph, with nodes lying between consecutive nodes of the original. This page relates the effective resistances of a network to the response matrix of its dual, through the circular split weights of the resistance distance.

**Setting.** An electrical network $\mathcal{E}$ is a connected graph $\Gamma$ with positive edge conductances $\omega$ and a set of boundary nodes; it is *circular* if $\Gamma$ is embedded in a disk with the $n$ nodes on the boundary circle in order $1,\dots,n$. The effective resistance between nodes $i,j$ is, by Kirchhoff's formula,

$$R_{ij} = \frac{T(\Gamma/ij;\omega)}{T(\Gamma;\omega)},$$

with $T(\Gamma;\omega)=\sum_{\tau}\prod_{e\in\tau}\omega(e)$ the weighted spanning-tree polynomial (the sum running over the spanning trees $\tau$ of $\Gamma$) and $\Gamma/ij$ the graph with $i,j$ glued; $R_{ii}=0$. With node indices taken modulo $n$, set

$$\omega_{ij} = \tfrac12\bigl(R_{i,j} + R_{i+1,j+1} - R_{i,j+1} - R_{i+1,j}\bigr).$$

The response matrix $M_R(\mathcal{E})=(x_{ij})$ is the matrix of the linear map sending node voltages to node currents, after extending the voltages to all vertices so that Kirchhoff's current law holds at every interior vertex; it is the Schur complement, in the Laplacian of $\Gamma$, of the block of interior vertices. The dual network $\mathcal{E}^*$ has the dual graph $\Gamma^*$, the reciprocal conductance on each dual edge, and nodes $\bar 1,\dots,\bar n$, with $\bar j$ on the boundary circle between nodes $j$ and $j+1$; $x^*_{ij}$ are the entries of its response matrix.

**Theorem.** Let $\mathcal{E}$ be a connected circular electrical network and $\omega_{ij}$ the weights above; then these weights are, up to sign, the response-matrix entries of the dual network $\mathcal{E}^*$: $x^*_{ij}=-\omega_{ij}$ for all nodes $i,j$.

## Sources

- V. Gorbounov, A. Kazakov, "Electrical networks and data analysis in phylogenetics", *Data Analytics and Topology* 1(1) (2025), 33–45, Theorem 3.7, <https://doi.org/10.4310/daat.250513011206> (preprint arXiv:2501.01383).
