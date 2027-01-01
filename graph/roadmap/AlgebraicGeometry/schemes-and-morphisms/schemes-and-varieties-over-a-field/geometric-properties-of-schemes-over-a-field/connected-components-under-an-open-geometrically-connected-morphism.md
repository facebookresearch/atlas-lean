# Connected components under an open geometrically connected morphism

Let $f \colon X \to S$ be a morphism of schemes that is geometrically connected: for every field
$K$ and every morphism $\operatorname{Spec} K \to S$, the scheme $X \times_S \operatorname{Spec} K$
is nonempty and connected. Suppose also that $f$ sends open sets to open sets. For a topological
space $T$, let $\pi_0(T)$ be its set of connected components, with the quotient topology from $T$.
Then $f$ induces a homeomorphism

$$
\pi_0(X) \longrightarrow \pi_0(S),
$$

which sends the component of a point $x \in X$ to the component of $f(x)$. The scheme $S$ need not
be connected or nonempty.

Source: Mathlib, [`AlgebraicGeometry.Scheme.Hom.connectedComponentsHomeomorph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Geometrically/Connected.lean#L86 "AlgebraicGeometry.Scheme.Hom.connectedComponentsHomeomorph").
