# Stability of the tropical metric relative to the BHV metric

Fix $N \ge 4$ leaves and let $n = \binom{N}{2}$. As in the source, a tree $u$ on leaf set $[N]$ is a rooted binary tree whose root is an unlabelled vertex of degree $2$; it has $N$ external and $N-2$ internal edges, the two edges at the root counting as separate internal edges with their own coordinates, and all edge lengths are nonnegative. Represent $u$ by its tree metric $w^u = (w^u_{ij})_{1 \le i < j \le N}$, where $w^u_{ij}$ is the sum of edge lengths on the path between leaves $i$ and $j$, viewed as a point of the tropical projective torus $\mathbb{R}^n/\mathbb{R}\mathbf{1}$. The tropical metric on $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ is

$$ d_{\mathrm{tr}}([x],[y]) = \max_{1 \le i \le n}(x_i - y_i) - \min_{1 \le i \le n}(x_i - y_i), $$

and the palm tree space $\mathcal{P}_N$ is the space of trees with $N$ leaves equipped with $d_{\mathrm{tr}}$. Let $d_{\mathrm{BHV}}$ be the Billera–Holmes–Vogtmann geodesic metric on the same trees, extended to include external edge lengths (Euclidean within each orthant, with the external lengths forming an extra Euclidean factor).

**Theorem (stability).** For any two trees $u, u'$ with $N$ leaves,

$$ d_{\mathrm{tr}}(u, u') \le \sqrt{N+1}\, d_{\mathrm{BHV}}(u, u'), $$

and $\sqrt{N+1}$ is the smallest constant for which this holds for all pairs. No reverse inequality holds: there are distinct trees at tropical distance $0$ but positive BHV distance (the two spaces are not isometric). Both the sharpness and this example use the rooted convention: the source's example consists of two trees on four leaves that differ only by exchanging the lengths of the two root edges, which become the same tree once the root is suppressed.

## Expansion

- Prove (derived, not stated in the source) that for unrooted trees, with the root suppressed, the bound holds with the constant $\sqrt{N}$.
- Prove the bound by bounding $d_{\mathrm{tr}}$, within one orthant, by the edge-length differences on the symmetric difference of two leaf-to-leaf paths, which has at most $N+1$ edges, and cutting the BHV geodesic into orthant pieces (derived, not stated in the source, whose proof counts the differences otherwise).

The theorem means that a perturbation of a tree that is small in BHV distance stays small in palm tree space. Distance-threshold procedures such as single-linkage clustering therefore carry over from BHV space to the tropical setting. The same source shows that open tropical balls are open polytopes generating the Euclidean topology on $\mathbb{R}^{n-1}$ (Theorem 19), and that $\mathcal{P}_N$ is complete and separable (Propositions 21 and 22), so it supports Fréchet-type statistics.

## Sources

- A. Monod, B. Lin, R. Yoshida and Q. Kang, "Tropical Geometry of Phylogenetic Tree Space: A Statistical Perspective", arXiv:1805.12400 (2018), <https://doi.org/10.48550/arXiv.1805.12400>. Theorem 11 (stability), Definition 7 (tropical metric), Definition 9 (palm tree space), Theorem 19, Propositions 21–22. Published version: Vietnam Journal of Mathematics (2026), <https://doi.org/10.1007/s10013-026-00795-w>.
