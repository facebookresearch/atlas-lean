# Stability of the tropical metric relative to the BHV metric

Fix $N \ge 4$ leaves and let $n = \binom{N}{2}$. As in the source, a tree $u$ on leaf set $[N]$ is a rooted binary tree whose root is an unlabelled vertex of degree $2$; it has $N$ external and $N-2$ internal edges, the two edges at the root counting as separate internal edges with their own coordinates, and all edge lengths are nonnegative. Represent $u$ by its tree metric $w^u = (w^u_{ij})_{1 \le i < j \le N}$, where $w^u_{ij}$ is the sum of edge lengths on the path between leaves $i$ and $j$, viewed as a point of the tropical projective torus $\mathbb{R}^n/\mathbb{R}\mathbf{1}$. The tropical metric on $\mathbb{R}^n/\mathbb{R}\mathbf{1}$ is

$$ d_{\mathrm{tr}}([x],[y]) = \max_{1 \le i \le n}(x_i - y_i) - \min_{1 \le i \le n}(x_i - y_i), $$

and the palm tree space $\mathcal{P}_N$ is the space of trees with $N$ leaves equipped with $d_{\mathrm{tr}}$. Let $d_{\mathrm{BHV}}$ be the Billera–Holmes–Vogtmann geodesic metric on the same trees, extended to include external edge lengths (Euclidean within each orthant, with the external lengths forming an extra Euclidean factor).

**Theorem (stability).** For any two trees $u, u'$ with $N$ leaves,

$$ d_{\mathrm{tr}}(u, u') \le \sqrt{N+1}\, d_{\mathrm{BHV}}(u, u'), $$

and $\sqrt{N+1}$ is the smallest constant for which this holds for all pairs. No reverse inequality holds: there are distinct trees at tropical distance $0$ but positive BHV distance (the two spaces are not isometric). Both the sharpness and this example use the rooted convention: the source's example consists of two trees on four leaves that differ only by exchanging the lengths of the two root edges, which become the same tree once the root is suppressed, and for unrooted trees the argument below gives the constant $\sqrt{N}$.

## Expansion

Within one orthant, let $\delta_e$ be the difference of the lengths of edge $e$ in $u$ and $u'$, so $d_{\mathrm{BHV}}(u,u')^2 = \sum_e \delta_e^2$ over the $2N-2$ edges. With $P_{ij}$ the path between leaves $i$ and $j$, $w^u_{ij} - w^{u'}_{ij} = \sum_{e \in P_{ij}} \delta_e$, so $d_{\mathrm{tr}}(u,u')$ is a difference $\sum_{e \in P_{ij}} \delta_e - \sum_{e \in P_{kl}} \delta_e$ in which the edges common to both paths cancel, and $d_{\mathrm{tr}}(u,u') \le \sum_{e \in P_{ij} \triangle P_{kl}} |\delta_e|$. For $N \ge 4$ the symmetric difference of two leaf-to-leaf paths has at most $N+1$ edges: for four distinct leaves the $N-4$ pendant edges of the other leaves lie on neither path, and the inner path of the quartet spanned by $i,j,k,l$, at least one edge, lies on both or on neither; for three distinct leaves the symmetric difference is a single leaf-to-leaf path, which misses the $N-2$ other pendant edges. Cauchy–Schwarz over at most $N+1$ terms gives $d_{\mathrm{tr}} \le \sqrt{N+1}\, d_{\mathrm{BHV}}$. The source instead bounds $d_{\mathrm{tr}}$ by the sum of all $N-2$ internal differences and four external ones and applies Cauchy–Schwarz with the factor $N+1$; that sum has $N+2$ terms, so the step as printed gives only $\sqrt{N+2}$. For trees in different orthants, cut the unique BHV geodesic into pieces lying in single orthants, apply the bound to each piece, and add them up using the triangle inequality for $d_{\mathrm{tr}}$. An explicit pair of caterpillar-type trees attains $d_{\mathrm{tr}} = N+1$ and $d_{\mathrm{BHV}} = \sqrt{N+1}$, so the constant is sharp.

The theorem means that a perturbation of a tree that is small in BHV distance stays small in palm tree space. Distance-threshold procedures such as single-linkage clustering therefore carry over from BHV space to the tropical setting. The same source shows that open tropical balls are open polytopes generating the Euclidean topology on $\mathbb{R}^{n-1}$ (Theorem 19), and that $\mathcal{P}_N$ is complete and separable (Propositions 21 and 22), so it supports Fréchet-type statistics.

## Sources

- A. Monod, B. Lin, R. Yoshida and Q. Kang, "Tropical Geometry of Phylogenetic Tree Space: A Statistical Perspective", arXiv:1805.12400 (2018), <https://doi.org/10.48550/arXiv.1805.12400>. Theorem 11 (stability), Definition 7 (tropical metric), Definition 9 (palm tree space), Theorem 19, Propositions 21–22. Published version: Vietnam Journal of Mathematics (2026), <https://doi.org/10.1007/s10013-026-00795-w>.
