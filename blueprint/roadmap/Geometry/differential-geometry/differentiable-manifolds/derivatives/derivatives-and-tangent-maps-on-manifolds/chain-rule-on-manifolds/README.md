# Chain rule on manifolds

Let $M$, $M'$, $M''$ be spaces with atlases modelled, through models with corners $I$, $I'$, $I''$, on normed spaces $E$, $E'$, $E''$ over a nontrivially normed field $\mathbb{K}$; no smoothness of the transition maps is needed. If $f:M\to M'$ is differentiable at $x$ and $g:M'\to M''$ is differentiable at $f(x)$, then the derivative of $g\circ f$ at $x$ is the composite of the derivatives: $d(g\circ f)_x=dg_{f(x)}\circ df_x$.

## Idea

Read in charts, $g\circ f$ is the composite of $g$ written in charts at $f(x)$ and $g(f(x))$ with $f$ written in charts at $x$ and $f(x)$, at least near $x$: continuity of $f$ at $x$ keeps nearby points inside the chart around $f(x)$. The chain rule for Fréchet derivatives in normed spaces then gives the formula. This is one reason continuity is built into the definition of differentiability on manifolds, and it can be read back off: a map differentiable at a point is continuous there.

For a curve $\gamma$ through $x$ with velocity $v$, the curve $f\circ\gamma$ has velocity $df_x(v)$, and applying $g$ afterwards pushes it on by $dg_{f(x)}$. So derivatives compose like the maps themselves; in particular, for maps differentiable everywhere, the tangent map of $g\circ f$ is the composite of the tangent maps of $g$ and $f$.

## Statements

- [Chain rule for the derivative](chain-rule-for-the-derivative.md) — the main statement.
- [Chain rule for given derivatives](chain-rule-for-given-derivatives.md) — the same rule stated for maps known to have given derivatives.
- [Differentiable maps are continuous](differentiable-maps-are-continuous.md) — the continuity that lets charts be composed.

## Sources

- Mathlib, [Mathlib/Geometry/Manifold/MFDeriv/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L1241 "mfderiv_comp"), for the composition rules.
