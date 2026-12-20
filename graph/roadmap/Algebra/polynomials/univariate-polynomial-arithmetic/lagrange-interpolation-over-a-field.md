# Lagrange interpolation over a field

Let $S$ be a finite index set, let the nodes $x_i\in F$ for $i\in S$ be pairwise distinct in a field $F$, and prescribe values $y_i\in F$. The unique $p\in F[X]$ of degree less than $|S|$ with $p(x_i)=y_i$ for every $i\in S$ is

$$
p(X)=\sum_{i\in S} y_i\prod_{\substack{j\in S\\j\ne i}}\frac{X-x_j}{x_i-x_j}.
$$

Each denominator is a nonzero scalar. With the zero polynomial assigned degree $-\infty$, the statement includes $S=\varnothing$: the interpolant is then zero.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), Version 2, 2008, §7.2.3, Theorem 7.15, p. 181, for the interpolation formula and uniqueness.
- Mathlib: [characterization of the interpolating polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L374 "Lagrange.eq_interpolate_iff"), with [the formula on a finite set of nodes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L298 "Lagrange.interpolate") and [the empty set of nodes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L309 "Lagrange.interpolate_empty").
