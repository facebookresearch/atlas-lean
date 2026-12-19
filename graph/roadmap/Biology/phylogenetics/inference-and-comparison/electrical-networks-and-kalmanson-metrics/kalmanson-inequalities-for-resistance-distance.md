# Kalmanson inequalities for resistance distance

In a circular electrical network the nodes sit in order on the boundary of a disk. This page compares the effective resistances among any four nodes taken in that circular order, using the two four-point inequalities of Kalmanson.

**Setting.** An electrical network $\mathcal{E}$ is a connected graph $\Gamma$ with positive edge conductances $\omega$ and a set of boundary nodes; it is *circular* if $\Gamma$ is embedded in a disk with the $n$ nodes on the boundary circle in order $1,\dots,n$. The effective resistance between nodes $i,j$ is, by Kirchhoff's formula,

$$R_{ij} = \frac{T(\Gamma/ij;\omega)}{T(\Gamma;\omega)},$$

with $T(\Gamma;\omega)=\sum_{\tau}\prod_{e\in\tau}\omega(e)$ the weighted spanning-tree polynomial (the sum running over the spanning trees $\tau$ of $\Gamma$) and $\Gamma/ij$ the graph with $i,j$ glued. Four nodes $i_1,i_2,i_3,i_4$ are in circular order when they appear in this order around the boundary circle.

**Theorem.** If $\mathcal{E}$ is a connected circular network, then for any four nodes $i_1,i_2,i_3,i_4$ in circular order the Kalmanson inequalities hold:

$$R_{i_1i_3} + R_{i_2i_4} \ge R_{i_2i_3} + R_{i_1i_4}, \qquad R_{i_1i_3} + R_{i_2i_4} \ge R_{i_1i_2} + R_{i_3i_4}.$$

## Expansion

Kalmanson's condition is exactly the four-point condition for a metric that is a non-negative combination of circular split pseudometrics (Bandelt-Dress), so it identifies the class of distances a split network drawn on a circle can represent. For a planar network, the Kalmanson differences are minors of the response matrix, which are non-negative by Curtis-Ingerman-Morrow circular planarity.

## Sources

- V. Gorbounov, A. Kazakov, "Electrical networks and data analysis in phylogenetics", *Data Analytics and Topology* 1(1) (2025), 33–45, Theorem 3.9, <https://doi.org/10.4310/daat.250513011206> (preprint arXiv:2501.01383).
