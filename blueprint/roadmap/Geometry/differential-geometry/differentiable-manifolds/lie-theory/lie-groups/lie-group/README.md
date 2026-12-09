# Lie group

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic). A Lie group of class $C^n$ modelled on $I$ is a group $G$ with a topology and an atlas of charts to $H$ such that $G$ is a $C^n$ manifold modelled on $I$, multiplication $G\times G\to G$ is $C^n$ (with $G\times G$ modelled on the product model with corners $I\times I$), and inversion $G\to G$ is $C^n$. An additive Lie group is the same notion for an additive group, with addition and negation. The definition requires neither the Hausdorff property, nor second countability, nor finite dimension.

## Idea

A Lie group is a group on which one can do calculus: the group operations are smooth maps. Classical examples are $\mathbb{R}^n$ under addition, the circle of unit complex numbers, and the matrix groups such as $GL_n(\mathbb{R})$, $SO(n)$ and $SL_n(\mathbb{C})$. Because the definition allows any nontrivially normed field, any normed space and models with corners, it also covers complex and $p$-adic Lie groups and infinite-dimensional ones, such as the group of invertible elements of a complete normed algebra.

Smoothness of the operations is strong. Translations $h\mapsto gh$ are diffeomorphisms, so the group looks the same near every point, and much of its structure is governed by what happens near the identity: this is what the Lie algebra captures. The statements listed below record that inversion is smooth (the defining axiom, restated as a theorem), and derive that a Lie group is in particular a topological group and that products of Lie groups are Lie groups.

## Statements

- [Lie group](lie-group.md) — the main definition: a group whose operations are $C^n$ maps.
- [Additive Lie group](additive-lie-group.md) — the same notion written additively.
- [Inversion in a Lie group is smooth](inversion-in-a-lie-group-is-smooth.md) — the smoothness of inversion, as a statement in its own right.
- [A Lie group is a topological group](a-lie-group-is-a-topological-group.md) — the underlying topological structure.
- [Product of two Lie groups](product-of-two-lie-groups.md) — products stay in the class.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/LieGroup.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LieGroup.lean#L72 "LieGroup").
