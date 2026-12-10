# Genus decomposition formula for semistable curve skeletons

For any semistable model $\mathcal{X}$ of a smooth proper connected curve $X/K$, the genus of $X$ splits as $g(X) = b_1(\Sigma(X, \mathcal{X})) + \sum_v g(v)$, the sum of the first Betti number of the skeleton and the component genera.

Let $\mathcal{X}$ be a semistable model over $K^\circ$ of a smooth proper connected curve $X/K$, with dual intersection graph $G(\mathcal{X}) = (V, E, \ell, g)$ and Berkovich skeleton $\Sigma = \Sigma(X, \mathcal{X})$. Then the arithmetic (and geometric) genus of $X$ satisfies

$$g(X) = b_1(\Sigma) + \sum_{v \in V} g(v) = (|E| - |V| + 1) + \sum_{v \in V} g(\widetilde{C}_v),$$

where $b_1(\Sigma) = \dim_{\mathbb{Q}} H_1(\Sigma, \mathbb{Q}) = \dim_{\mathbb{Q}} H_1(X^{\mathrm{an}}, \mathbb{Q})$ is the first Betti number of the Berkovich analytification $X^{\mathrm{an}}$ (independent of the choice of semistable model).

In particular, $0 \le b_1(X^{\mathrm{an}}) \le g(X)$, with $b_1(X^{\mathrm{an}}) = 0$ if and only if $X^{\mathrm{an}}$ is contractible (good reduction or tree-like degeneration), and $b_1(X^{\mathrm{an}}) = g(X)$ if and only if $g(v) = 0$ for every component $v \in V$ (totally degenerate / Mumford curve).

## Depends on

- [Dual intersection graph and edge lengths of a semistable model](dual-intersection-graph-and-edge-lengths.md)
- [Vertex-weighted metric graph (abstract Baker–Payne–Rabinoff skeleton)](metric-graph-and-vertex-weighted-skeleton.md)
- [Berkovich skeleton and strong deformation retraction for semistable curves](berkovich-skeleton-and-retraction-for-curves.md)

## Proof depends on

- [Berkovich skeleton and strong deformation retraction for semistable curves](berkovich-skeleton-and-retraction-for-curves.md)

## Sources

- Qing Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6, Oxford University Press, 2002 ([doi:10.1093/oso/9780198502845.001.0001](https://doi.org/10.1093/oso/9780198502845.001.0001)), Section 10.3, Corollary 10.3.18, p. 497.
- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Section 4.9 and Section 4.16, pp. 86–89.
