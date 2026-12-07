# Hardmax attention equilibria, Voronoi partitions, and polytope vertices

At $\beta = +\infty$, identity-value spherical hardmax freezes every configuration on $(\mathbb{S}^{d-1})^n$, whereas unprojected hardmax updates map each token into the exposed face maximizing its linear functional on the token convex polytope.

Let $d \ge 2$ and $n \ge 2$, and consider the zero-temperature hardmax operator $F^\infty$ on $(\mathbb{S}^{d-1})^n$ (and the unprojected hardmax map on $(\mathbb{R}^d)^n$).

1. **Spherical identity-value freezing.** For $Q = K = V = I_d$ on $(\mathbb{S}^{d-1})^n$, every pairwise-distinct configuration $x = (x_1, \dots, x_n)$ satisfies $\langle x_i, x_i \rangle = 1 > \langle x_i, x_j \rangle$ for all $j \ne i$, so $M_i(x) = \{i\}$, each $x_i$ lies strictly in the interior of its spherical Voronoi cell $\mathcal{V}_i(x)$, and $F_i^\infty(x) = \mathbf{P}_{x_i^\perp}(x_i) = 0$. Even with duplicate tokens ($M_i(x) = \{j : x_j = x_i\}$), their average equals $x_i$, so every configuration in $(\mathbb{S}^{d-1})^n$ is a fixed point of $F^\infty$.

2. **Exposed-face support for unprojected tokens (elementary convex-hull property).** If tokens $x_1, \dots, x_n \in \mathbb{R}^d$ are not constrained to the unit sphere under the unprojected hardmax update $x_i^+ = |M_i(x)|^{-1} \sum_{j \in M_i(x)} x_j$ with $M_i(x) = \arg\max_{1 \le k \le n} \langle x_i, x_k \rangle$, then every $x_j$ ($j \in M_i(x)$) maximizes $z \mapsto \langle x_i, z \rangle$ over the convex polytope $P = \operatorname{conv}\{x_1, \dots, x_n\}$, so $x_i^+$ lies in the exposed face $\arg\max_{z \in P} \langle x_i, z \rangle$ (and is a vertex of $P$ whenever the maximizer $M_i(x)$ is a singleton; ties can produce non-vertex exposed-face fixed points such as edge midpoints).

## Depends on

- [Zero-temperature hardmax attention and spherical Voronoi cells](hardmax-attention-voronoi-operator.md)
- [Zero-temperature hardmax limit freezes distinct two-token configurations](hardmax-limit-freezes-distinct-two-tokens.md)
- [Attention outputs lie in the convex hull of the values](../softmax-attention-basics/attn-mem-convex-hull.md)
- [Convexity of the cells](../../../computational-geometry/voronoi-diagrams/convex-voronoi-diagram.md)

## Proof depends on

- [Zero-temperature hardmax attention and spherical Voronoi cells](hardmax-attention-voronoi-operator.md)
- [Zero-temperature hardmax limit freezes distinct two-token configurations](hardmax-limit-freezes-distinct-two-tokens.md)
- [Attention outputs lie in the convex hull of the values](../softmax-attention-basics/attn-mem-convex-hull.md)
- [Convexity of the cells](../../../computational-geometry/voronoi-diagrams/convex-voronoi-diagram.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.2 and Section 5 (hardmax fixed points and convex-hull geometry). <https://doi.org/10.1090/bull/1863>
