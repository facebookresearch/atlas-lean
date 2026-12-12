# Deficiency of an E-graph

For an E-graph `G` with $m$ vertices, `G.deficiency` is
$\delta = m - \ell - \dim S$, where $\ell$ is the number of connected components of the undirected
graph on the vertices in which $i \ne j$ are adjacent when $(i, j)$ or $(j, i)$ is an edge, and
$S$ is the stoichiometric subspace of `G.network`, the span of the edge vectors $y_j - y_i$ (with
$y_i$ the vertex positions).

## Sources

- D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388; numbering of arXiv:2412.13367 (the version read), Definition 2.6.
