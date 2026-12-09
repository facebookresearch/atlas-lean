# Additive Lie group

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic).

An additive Lie group of class $C^n$ modelled on $I$ is an additive group $G$ with a topology and an atlas of charts to $H$ such that:

1. $G$ is a $C^n$ manifold modelled on $I$;
2. addition $G\times G\to G$, $(a,b)\mapsto a+b$, is $C^n$, where $G\times G$ is modelled on the product model with corners $I\times I$;
3. negation $G\to G$, $a\mapsto -a$, is $C^n$.

## Sources

- Mathlib, [`LieAddGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LieGroup.lean#L61 "LieAddGroup").
