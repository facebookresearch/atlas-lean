# Codimension under open immersions

Let $j : U \to X$ be an open immersion of schemes. For every point $u \in U$,

$$\operatorname{codim}_X(j(u)) = \operatorname{codim}_U(u).$$

Here the codimension of a point $x$ is the supremum of the lengths $n$ of chains
$x = x_0, \ldots, x_n$ in which each $x_{i+1}$ is a strict generalization of $x_i$: the two
points are distinct and $x_i \in \overline{\{x_{i+1}\}}$. The supremum is $\infty$ if the
lengths are unbounded.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/AlgebraicGeometry/Properties.lean`, `AlgebraicGeometry.coheight_eq_of_isOpenImmersion`
  (line 361).
