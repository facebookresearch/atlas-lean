# Smooth multiplication on a manifold

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic).

Let $G$ be a set with a binary multiplication (no associativity or unit is required), a topology and an atlas of charts to $H$. Then $G$ has $C^n$ multiplication for $I$ when:

1. $G$ is a $C^n$ manifold modelled on $I$;
2. multiplication $G\times G\to G$, $(a,b)\mapsto ab$, is $C^n$, where $G\times G$ is modelled on the product model with corners $I\times I$.

A monoid with this property is called a $C^n$ monoid.

## Sources

- Mathlib, [`ContMDiffMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/Monoid.lean#L66 "ContMDiffMul").
