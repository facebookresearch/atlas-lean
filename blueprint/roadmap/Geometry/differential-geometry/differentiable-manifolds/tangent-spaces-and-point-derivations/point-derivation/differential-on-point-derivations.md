# Differential of a smooth map on point derivations

Let $𝕜$ be a nontrivially normed field. Let $E$ and $E'$ be normed spaces over $𝕜$, $H$ and $H'$ topological spaces, $I$ a model with corners embedding $H$ into $E$ and $I'$ one embedding $H'$ into $E'$. Let $M$ and $M'$ be charted spaces modelled on $H$ and $H'$. Let $f:M\to M'$ be a $C^\infty$ map for the models $I$ and $I'$, and let $x\in M$ and $y\in M'$ with $f(x)=y$.

The differential of $f$ from $x$ to $y$ is the $𝕜$-linear map from point derivations at $x$ on $M$ to point derivations at $y$ on $M'$ that sends $v$ to the point derivation $g\mapsto v(g\circ f)$, for $g$ a $C^\infty$ function $M'\to𝕜$.

The point $y$ is given separately, together with the equality $f(x)=y$.

## Sources

- Mathlib, [`hfdifferential`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/DerivationBundle.lean#L126 "hfdifferential").
