# Differentiable maps between manifolds

Let $\mathbb{K}$ be a nontrivially normed field, and let $E$ and $E'$ be normed spaces over $\mathbb{K}$. Let $I$ be a model with corners on $E$ with model space $H$, and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ and $M'$ be topological spaces with atlases of charts to $H$ and $H'$; no smoothness of the transition maps is assumed.

A map $f:M\to M'$ is differentiable when it is differentiable at every point $x\in M$: it is continuous at $x$, and, read in the preferred charts at $x$ and $f(x)$ composed with $I$ and $I'$, it is Fréchet differentiable at the image of $x$ within the range of $I$.

## Sources

- Mathlib, [`MDifferentiable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L278 "MDifferentiable").
