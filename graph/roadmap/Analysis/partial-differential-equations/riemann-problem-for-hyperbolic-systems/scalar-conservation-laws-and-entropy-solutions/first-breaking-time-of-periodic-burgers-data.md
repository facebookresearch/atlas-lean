# First breaking time of C¹ periodic Burgers data

Let $g:\mathbb R\to\mathbb R$ be continuously differentiable and $2\pi$-periodic. Its *first breaking time* $T^*(g)\in(0,\infty]$ is the supremum of the $T>0$ for which the inviscid Burgers equation $u_t+uu_x=0$ has a classical $C^1$ solution on $[0,T)\times\mathbb R$ with $u(0,\cdot)=g$.

- If $g$ is constant, then $u\equiv g$ is a global classical solution and $T^*(g)=\infty$.
- Otherwise $\min g'<0$ and

$$
T^*(g)=-\frac1{\min g'}.
$$

A classical solution exists on $[0,T^*(g))\times\mathbb R$, and none exists on $[0,T)\times\mathbb R$ for any $T>T^*(g)$.

## Depends on

- [Classical `C¹` solution of a scalar conservation law](is-classical-c1-solution.md): classical $C^1$ solutions of a scalar conservation law.

## Proof depends on

- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a periodic function with nonnegative derivative is constant.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): $g'$ attains its minimum on a compact period.
- [Upper bound for a continuous image of a compact set](../../../../Topology/ordered-topological-spaces/upper-bound-for-a-continuous-image-of-a-compact-set.md): $g$ and $g'$ are bounded.
- [Initial-label map for the inviscid Burgers equation](initial-label-map-for-inviscid-burgers.md): the characteristic map $a\mapsto a+tg(a)$.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): each $x$ is $a+tg(a)$ for some $a$.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the label $a(t,x)$ depends $C^1$ on $(t,x)$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): derivatives of $g(a(t,x))$.
- [Reconstruction along classical Burgers characteristics](reconstruction-along-classical-burgers-characteristics.md): any classical solution is constant along characteristics.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
