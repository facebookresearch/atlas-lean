# Disjoint union of two manifolds

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$, $H$ a topological space and $I$ a model with corners on $E$ with model space $H$. Let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $M$ and $M'$ be $C^n$ manifolds with respect to $I$, both charted on the same space $H$.

Then the disjoint union $M\sqcup M'$ is a $C^n$ manifold with respect to $I$. Here $M\sqcup M'$ has the disjoint-union topology; when $H$ is nonempty its atlas consists of the charts of $M$ and the charts of $M'$ transported along the inclusions into $M\sqcup M'$, the chosen chart at a point of $M$ (resp. $M'$) being the transported chosen chart of $M$ (resp. $M'$); when $H$ is empty, $M$ and $M'$ are empty.

## Sources

- Mathlib, [`IsManifold.disjointUnion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L961 "IsManifold.disjointUnion").
