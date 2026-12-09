# Spheres as smooth manifolds

Let $E$ be a real inner product space of finite dimension $n+1$, and let $S=\{x\in E:\|x\|=1\}$ be its unit sphere. With the atlas of stereographic charts, each defined on the sphere minus one point and taking values in the Euclidean space $\mathbb{R}^n$, the sphere $S$ is an analytic manifold (of class $C^\omega$) without boundary, modelled on $\mathbb{R}^n$.

## Idea

For $n\ge1$ the sphere cannot be covered by a single chart: it is compact, and a nonempty open subset of $\mathbb{R}^n$ is not. Removing one point helps. Stereographic projection from $v\in S$ sends a point $x\neq v$ to where the line through $v$ and $x$ meets the hyperplane tangent to $S$ at $-v$, and this flattens $S\setminus\{v\}$ onto a copy of $\mathbb{R}^n$. Two projections, from $v$ and from $-v$, already cover the sphere. The changes of charts are explicit rational maps, hence analytic, and this gives $S$ its manifold structure.

The structure fits the ambient space. The inclusion $S\hookrightarrow E$ is analytic, and its differential at $v$ maps the tangent space onto the hyperplane $v^\perp$, the familiar tangent plane of a sphere. For example, the unit circle in $\mathbb{C}\cong\mathbb{R}^2$ becomes a one-dimensional manifold in this way.

## Statements

- [The unit sphere is an analytic manifold](the-unit-sphere-is-an-analytic-manifold.md) — the manifold structure.
- [Stereographic chart with values in Euclidean space](stereographic-chart-into-euclidean-space.md) — the charts of that structure.
- [The inclusion of the sphere is smooth of every order](inclusion-of-the-sphere-is-smooth.md) — the structure is compatible with the ambient space.
- [The tangent space of the sphere is an orthogonal complement](sphere-tangent-space-orthogonal-complement.md) — tangent spaces of the sphere seen as hyperplanes of $E$.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Instances/Sphere.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L386 "EuclideanSpace.instIsManifoldSphere"), where the declarations of this card are stated.
