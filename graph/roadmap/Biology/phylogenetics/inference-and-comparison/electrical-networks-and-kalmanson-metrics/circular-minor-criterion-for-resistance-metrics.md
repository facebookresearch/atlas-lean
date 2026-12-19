# Circular-minor criterion for resistance metrics

Not every metric with the Kalmanson property is the resistance distance of a circular electrical network. This page gives a test for which Kalmanson metrics are, stated through the minors of a matrix built from the metric's circular split weights.

**Setting.** An electrical network $\mathcal{E}$ is a connected graph $\Gamma$ with positive edge conductances $\omega$ and a set of boundary nodes; it is *circular* if $\Gamma$ is embedded in a disk with the $n$ nodes on the boundary circle in order $1,\dots,n$. Its resistance metric is the matrix of effective resistances $R_{ij} = T(\Gamma/ij;\omega)/T(\Gamma;\omega)$, with $T(\Gamma;\omega)=\sum_{\tau}\prod_{e\in\tau}\omega(e)$ the weighted spanning-tree polynomial (the sum running over the spanning trees $\tau$ of $\Gamma$) and $\Gamma/ij$ the graph with $i,j$ glued. A metric $D=(d_{ij})$ on $1,\dots,n$, placed in this order on a circle, is a *Kalmanson metric* if for any four points $i_1,i_2,i_3,i_4$ in circular order $d_{i_1i_3}+d_{i_2i_4}\ge d_{i_2i_3}+d_{i_1i_4}$ and $d_{i_1i_3}+d_{i_2i_4}\ge d_{i_1i_2}+d_{i_3i_4}$. With indices taken modulo $n$, set $\omega_{ij}=\tfrac12(d_{i,j}+d_{i+1,j+1}-d_{i,j+1}-d_{i+1,j})$, and let $M(D)$ be the $n\times n$ matrix with $M(D)_{ii}=\sum_{k\ne i}\omega_{ik}$ and $M(D)_{ij}=-\omega_{ij}$ for $i\ne j$. For disjoint ordered sets of points $P=(p_1,\dots,p_k)$ and $Q=(q_1,\dots,q_k)$ such that $p_1,\dots,p_k,q_k,\dots,q_1$ lie in non-overlapping circular order around the circle, the determinant of the submatrix of $M(D)$ with rows $P$ and columns $Q$ is a circular $k\times k$ minor.

**Theorem.** A Kalmanson metric $D$ is the resistance metric of a connected circular electrical network iff the associated matrix $M(D)$ has rank $n-1$ and all its circular $k\times k$ minors, multiplied by $(-1)^k$, are non-negative.

## Sources

- V. Gorbounov, A. Kazakov, "Electrical networks and data analysis in phylogenetics", *Data Analytics and Topology* 1(1) (2025), 33–45, Theorem 3.20, <https://doi.org/10.4310/daat.250513011206> (preprint arXiv:2501.01383).
