# Regularizer and relative diameter in online convex optimization

Let $K$ be a nonempty bounded closed convex subset of $\mathbb R^d$. A regularizer $R$ for the
local-norm analysis is real-valued and twice differentiable at every point of $K$, with derivatives
taken in the ambient space. Strong convexity and smoothness are imposed in Hessian form:
there are constants $0<\alpha\le\beta$ such that for every $z\in K$ and $v\in\mathbb R^d$,

$$
\alpha\|v\|_2^2 \le v^\top \nabla^2 R(z)v \le \beta\|v\|_2^2 .
$$

Here $\nabla^2R(z)$ denotes the Hessian and $\|\cdot\|_2$ the Euclidean norm.
The diameter of $K$ relative to $R$ is the nonnegative number $D_R$ given by

$$
D_R^2=\max_{x,y\in K}\bigl(R(x)-R(y)\bigr).
$$

## Depends on

- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)

## Proof depends on

None.

## Sources

- E. Hazan, *Introduction to Online Convex Optimization*, second edition, [author’s text, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §2.1, pp. 17–18 (Euclidean setting and Hessian convention), and §5.1, p. 72 (regularizer and diameter).
