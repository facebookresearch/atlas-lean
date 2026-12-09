# Riemannian manifold (distance equal to path length)

Let $E$ be a real normed space and $I$ a model with corners on $E$ with model space $H$. Let $M$ be a topological space with an atlas of charts to $H$, and suppose $M$ also carries an extended pseudometric $\operatorname{edist}$, whose topology is not required to be the given topology of $M$. Suppose each tangent space $T_xM$ carries an inner product compatible with its topology, with no continuity or smoothness in $x$ required.

Then $M$ is a Riemannian manifold for $I$ when, for all $x,y\in M$, $\operatorname{edist}(x,y)$ equals the Riemannian extended distance from $x$ to $y$ computed with the norms of these inner products: the infimum, over continuous paths $\gamma:[0,1]\to M$ from $x$ to $y$ that are $C^1$, of $\int_0^1\lVert\gamma'(t)\rVert\,dt$. The condition does not include that $M$ is a $C^n$ manifold.

## Sources

- Mathlib, [`IsRiemannianManifold`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L80 "IsRiemannianManifold").
