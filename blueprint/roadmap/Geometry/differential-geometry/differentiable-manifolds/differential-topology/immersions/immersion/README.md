# Immersion

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ immersion when, for one normed space $F$ chosen once for all points, around every $x\in M$ and $f(x)$ there are charts of the maximal $C^n$ atlases, the first mapped by $f$ into the second, in which $f$ reads $u\mapsto L(u,0)$ for some continuous linear isomorphism $L:E\times F\to E'$.

## Idea

An immersion is a map that, near each point, looks like the inclusion of a coordinate subspace $\mathbb{R}^m\hookrightarrow\mathbb{R}^m\times\mathbb{R}^k$. It may fail to be injective or to be a homeomorphism onto its image: the figure-eight curve $t\mapsto(\sin 2t,\sin t)$ on the circle is an immersion that is not injective, and a line of irrational slope wound on a torus is an injective immersion whose image is dense.

For finite-dimensional real manifolds without boundary and $n\ge1$, the normal form above is equivalent, by the inverse function theorem, to the more familiar condition that the differential $df_x$ is injective at every point. Asking for the normal form directly also works for manifolds modelled on infinite-dimensional spaces, where the complement $F$ of the image of the differential has to be supplied. The pointwise notion fixes one point; the global notion asks for it at every point with a single complement $F$.

## Statements

- [Immersions](immersion.md) — the main definition, at every point with one complement.
- [Immersion at a point](immersion-at-a-point.md) — the same normal form required at a single point.

## Sources

- Mathlib, [`Manifold.IsImmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Immersion.lean#L801 "Manifold.IsImmersion").
- Mathlib, [`Manifold.IsImmersionAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Immersion.lean#L190 "Manifold.IsImmersionAt").
