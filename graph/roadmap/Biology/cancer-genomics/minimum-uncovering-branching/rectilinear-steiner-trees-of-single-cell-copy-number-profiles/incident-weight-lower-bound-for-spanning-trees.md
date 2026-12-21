# An incident-weight lower bound for spanning trees

**Setting.** Let $w$ give a real weight $w_{uv}$ to each pair of distinct nodes of the complete graph on a finite set $V$ of at least two nodes, and let $w_v = \min_{u \ne v} w_{vu}$ be the least weight at $v$. The weight $W(T)$ of a spanning tree $T$ is the sum of the weights of its edges.

**Theorem (incident-weight lower bound).** For every spanning tree $T$ of the complete graph on $V$ and every nonempty set $E \subseteq V$,

$$W(T) \;\ge\; \sum_{v \in V} w_v - \max_{v \in E} w_v .$$

No sign condition or triangle inequality on the weights is needed, and the strongest bound of this form takes $E$ to be one node of least $w_v$. In the exact search for a rectilinear Steiner minimum tree over subsets of Hanan-grid points ([Hanan-grid reduction for tumour copy-number phylogenies](hanan-grid-reduction-and-mst-lower-bound-for-copy-number-phylogenies.md)), where nodes $1, \dots, r$ are the only ones that may have degree $1$ in a minimum spanning tree (a Steiner node of degree $1$ never reduces the weight), taking $E = \{1, \dots, r\}$ gives the source's bound

$$W(\mathrm{MST}) \;\ge\; \sum_{v=1}^{n} w_v - \max_{1 \le v \le r} w_v ,$$

and a candidate subset whose bound already exceeds the best tree found so far can be skipped without computing its minimum spanning tree.

## Expansion

Root $T$ at any node $\rho \in E$. Each node $v \ne \rho$ is joined to its parent by an edge of weight $p_v \ge w_v$; these edges are distinct and are all the edges of $T$, so $W(T) = \sum_{v \ne \rho} p_v \ge \sum_v w_v - w_\rho \ge \sum_v w_v - \max_{v \in E} w_v$. The source roots the tree at a node eligible to be a leaf; any node serves.

## Sources

- S. A. Chowdhury, S. E. Shackney, K. Heselmeyer-Haddad, T. Ried, A. A. Schäffer, R. Schwartz, "Phylogenetic analysis of multiprobe fluorescence in situ hybridization data from tumor cell populations", Bioinformatics 29 (2013) i189–i198, Section 2.4 (Theorem 3, Inequality (1)), <https://doi.org/10.1093/bioinformatics/btt205> (PMC3694640).
