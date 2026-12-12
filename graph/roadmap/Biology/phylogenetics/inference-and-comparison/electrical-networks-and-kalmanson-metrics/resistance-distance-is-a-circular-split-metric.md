# Resistance distance is a circular split metric

A distance on points placed around a circle may be a non-negative combination of the cut pseudometrics of arcs, which is how split networks drawn on a circle represent distances. This page takes up that decomposition for the resistance distance of a circular electrical network and gives its weights.

**Setting.** An electrical network $\mathcal{E}$ is a connected graph $\Gamma$ with positive edge conductances $\omega$ and a set of boundary nodes; it is *circular* if $\Gamma$ is embedded in a disk with the $n$ nodes on the boundary circle in order $1,\dots,n$. The effective resistance between nodes $i,j$ is, by Kirchhoff's formula,

$$R_{ij} = \frac{T(\Gamma/ij;\omega)}{T(\Gamma;\omega)},$$

with $T(\Gamma;\omega)=\sum_{\tau}\prod_{e\in\tau}\omega(e)$ the weighted spanning-tree polynomial (the sum running over the spanning trees $\tau$ of $\Gamma$) and $\Gamma/ij$ the graph with $i,j$ glued; $R_{ii}=0$, and node indices are taken modulo $n$. Put a dual point $\bar j$ on the circle between nodes $j$ and $j+1$. For $i<j$, the chord from $\bar i$ to $\bar j$ cuts the nodes into the contiguous arc $\{i+1,\dots,j\}$ and its complement; this is the circular split $S_{ij}$. Its split pseudometric $D_{S_{ij}}$ has $D_{S_{ij}}(k,l)=1$ if exactly one of $k,l$ lies in $\{i+1,\dots,j\}$, and $D_{S_{ij}}(k,l)=0$ otherwise.

**Theorem.** If $\mathcal{E}$ is a connected circular electrical network, then $R$ is a circular split metric: $R = \sum_{i<j}\omega_{ij}D_{S_{ij}}$ over the circular splits $S_{ij}$ (contiguous arcs), with non-negative weights

$$\omega_{ij} = \tfrac12\bigl(R_{i,j} + R_{i+1,j+1} - R_{i,j+1} - R_{i+1,j}\bigr).$$

## Expansion

Kalmanson's condition is exactly the four-point condition for a metric that is a non-negative combination of circular split pseudometrics (Bandelt-Dress), so it identifies the class of distances a split network drawn on a circle can represent.

## Sources

- V. Gorbounov, A. Kazakov, "Electrical networks and data analysis in phylogenetics", *Data Analytics and Topology* 1(1) (2025), 33–45, Theorem 3.16 (with Theorems 3.9 and 3.14), <https://doi.org/10.4310/daat.250513011206> (preprint arXiv:2501.01383).
