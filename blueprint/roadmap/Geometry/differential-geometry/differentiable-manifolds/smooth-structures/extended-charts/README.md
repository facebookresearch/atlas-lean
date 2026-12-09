# Extended charts

Let $\mathbb{k}$ be a nontrivially normed field, $I$ a model with corners on a normed $\mathbb{k}$-vector space $E$ with model space $H$, and $M$ a topological space charted on $H$. The extended chart at $x\in M$ is the preferred chart $\varphi$ at $x$ followed by $I$: the partial bijection $I\circ\varphi$ from the domain of $\varphi$ to $E$, with inverse $\varphi^{-1}\circ I^{-1}$ on the set of points of $I(H)$ whose image under $I^{-1}$ lies in the image of $\varphi$. No manifold assumption on $M$ is needed.

## Idea

Charts land in the model space $H$, which may be a half-space or a quadrant rather than a vector space. Composing with $I$ moves everything into $E$, where differential calculus makes sense; derivatives of maps between manifolds are defined through these extended charts. For a manifold modelled on $E$ itself with the trivial model with corners ($I$ the identity of $E$), the extended chart is just the chart.

## Statements

- [Extended chart at a point](extended-chart-at-a-point.md) — the definition.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L436 "extChartAt"), where the declarations of this card are stated.
