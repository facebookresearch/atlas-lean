# The quadrant model with corners

Let $n$ be a natural number, and let $Q^n=\{x\in\mathbb{R}^n:x_i\ge0\text{ for all }i\}$ be the Euclidean quadrant. The quadrant model with corners is the model with corners over $\mathbb{R}$, with vector space $\mathbb{R}^n$ (the Euclidean space) and model space $Q^n$, defined as follows.

- Its map $Q^n\to\mathbb{R}^n$ is the inclusion. It is defined on all of $Q^n$, and its target is $\{x\in\mathbb{R}^n:x_i\ge0\text{ for all }i\}$.
- Its inverse sends $x\in\mathbb{R}^n$ to the point with coordinates $\max(x_i,0)$.

## Sources

- Mathlib, [`modelWithCornersEuclideanQuadrant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Real.lean#L231 "modelWithCornersEuclideanQuadrant").
