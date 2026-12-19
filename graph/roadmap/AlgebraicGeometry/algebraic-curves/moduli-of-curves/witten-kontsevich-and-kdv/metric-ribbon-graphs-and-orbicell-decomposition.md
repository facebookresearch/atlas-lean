# Metric ribbon graphs and the Strebel–Harer–Penner–Kontsevich orbicell decomposition

For $2g - 2 + n > 0$, Jenkins–Strebel quadratic differentials induce a canonical orbifold homeomorphism between $\mathcal{M}_{g,n}(\mathbb{C}) \times \mathbb{R}_{>0}^n$ and the space $\operatorname{RG}^{\mathrm{met}}_{g,n}$ of metric ribbon graphs of genus $g$ with $n$ labeled boundary faces and vertex valence at least $3$.

A **ribbon graph** (fatgraph) $\Gamma$ of type $(g, n)$ is a finite connected graph with all vertex valences $\ge 3$ equipped with a cyclic ordering of the half-edges at every vertex, whose thickening is an oriented surface of genus $g$ with $n$ boundary components labeled $1, \dots, n$ (so $|V| - |E| + n = 2 - 2g$). A **metric** on $\Gamma$ assigns a positive length $\ell_e \in \mathbb{R}_{>0}$ to every edge $e \in E(\Gamma)$; the perimeter $p_i$ of face $i$ is the sum of edge lengths along its boundary cycle (counting an edge twice if both sides bound face $i$).

**Theorem (Harer, Mumford, Penner, Strebel, Kontsevich).** For every $(C; p_1, \dots, p_n) \in \mathcal{M}_{g,n}(\mathbb{C})$ and every tuple of positive perimeters $(L_1, \dots, L_n) \in \mathbb{R}_{>0}^n$, there exists a unique Jenkins–Strebel meromorphic quadratic differential $q$ on $C$ whose horizontal critical trajectories form a metric ribbon graph $\Gamma$ of type $(g, n)$ with face perimeters $L_1, \dots, L_n$. This correspondence induces a homeomorphism of orbifolds

$$\mathcal{M}_{g,n}(\mathbb{C}) \times \mathbb{R}_{>0}^n \xrightarrow{\ \sim\ } \operatorname{RG}^{\mathrm{met}}_{g,n} = \bigsqcup_{\Gamma} \mathbb{R}_{>0}^{E(\Gamma)} / \operatorname{Aut}(\Gamma),$$

giving a cell decomposition whose top-dimensional cells (dimension $6g - 6 + 3n$) correspond to trivalent ribbon graphs ($|E| = 6g - 6 + 3n$, $|V| = 4g - 4 + 2n$).

## Depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Genus of a compact Riemann surface](../../jacobians-of-compact-riemann-surfaces/genus.md)
- [Strebel differentials with prescribed perimeters](strebel-differentials-with-prescribed-perimeters.md)

## Proof depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Genus of a compact Riemann surface](../../jacobians-of-compact-riemann-surfaces/genus.md)
- [Strebel differentials with prescribed perimeters](strebel-differentials-with-prescribed-perimeters.md)
- [The critical ribbon graph and its face perimeters](strebel-critical-graph-and-face-perimeters.md)
- [Reconstructing a Strebel surface from a metric ribbon graph](strebel-surface-from-metric-ribbon-graph.md)

## Expansion

The analytic existence and uniqueness theorem treats smooth curves with at least one marked point and positive perimeters. The critical-graph construction reads the edge lengths and face perimeters from the differential, and strip gluing reconstructs a pointed surface and differential from the graph. The remaining steps are to identify the orbifold charts, including their automorphism actions, prove compatibility with the topology across orbicell boundaries, and establish the comparison with the compactified moduli space.

## Sources

- K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete 5, Springer, 1984, Chapter VI, Theorem 23.5, pp. 135–146, [https://doi.org/10.1007/978-3-662-02414-0](https://doi.org/10.1007/978-3-662-02414-0).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §2, Theorem 2.2, pp. 5–10, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- M. Mulase and M. Penkava, *Ribbon graphs, quadratic differentials on Riemann surfaces, and algebraic curves defined over $\overline{\mathbb{Q}}$*, Asian J. Math. 2 (1998), §4–§5, pp. 875–920, [https://doi.org/10.4310/AJM.1998.v2.n4.a11](https://doi.org/10.4310/AJM.1998.v2.n4.a11).
