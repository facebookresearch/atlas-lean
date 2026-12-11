# Effective resistance is a metric on the nodes

Effective resistance measures how hard it is to drive a unit current between two nodes of a resistor network. This page asks whether the effective resistances between all pairs of nodes of a connected network behave as a distance on the set of nodes.

**Setting.** An electrical network $\mathcal{E}$ is a connected graph $\Gamma$ with positive edge conductances $\omega$ and a set of boundary nodes. The effective resistance between nodes $i,j$ is, by Kirchhoff's formula,

$$R_{ij} = \frac{T(\Gamma/ij;\omega)}{T(\Gamma;\omega)},$$

with $T(\Gamma;\omega)=\sum_{\tau}\prod_{e\in\tau}\omega(e)$ the weighted spanning-tree polynomial (the sum running over the spanning trees $\tau$ of $\Gamma$) and $\Gamma/ij$ the graph with $i,j$ glued; $R_{ii}=0$. A metric on the nodes is a function $R$ on pairs of nodes that is zero exactly on equal pairs, is symmetric and satisfies the triangle inequality $R_{ik}\le R_{ij}+R_{jk}$.

**Theorem.** For an electrical network $\mathcal{E}$ on a connected graph $\Gamma$, $R$ is a metric on the nodes.

## Sources

- V. Gorbounov, A. Kazakov, "Electrical networks and data analysis in phylogenetics", *Data Analytics and Topology* 1(1) (2025), 33–45, Theorem 3.6, <https://doi.org/10.4310/daat.250513011206> (preprint arXiv:2501.01383).
