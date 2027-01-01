# Quasi-Newton methods: core results

Descent methods that build an approximate Hessian from successive gradients: secant updates, their variational characterization, and global and superlinear convergence.

Mathematics Subject Classification (MSC2020): 90C53.

## Depends on

- [BFGS update](bfgs-update.md)
- [Wolfe curvature condition](../line-search-methods/curvature-condition.md)

## Proof depends on

None.

## Expansion

A good expansion replaces this node by pages that each state one result and cite the source they follow. It has at least these, in this order:

1. Davidon–Fletcher–Powell update, the Broyden class, and duality between direct and inverse updates
2. Symmetric rank-one update and its termination on quadratics
3. Least-change characterization of the BFGS update in a weighted Frobenius norm
4. BFGS with a positive definite initial approximation and exact line search generates conjugate directions on a strictly convex quadratic
5. Powell's global convergence theorem for BFGS with Wolfe steps on convex functions
6. Dennis–Moré characterization of superlinear convergence
7. Limited-memory BFGS and its two-loop recursion
8. Local convergence of the Gauss–Newton iteration for nonlinear least squares with small residual

It also uses these results, which belong to other subjects (codes in brackets). Link a page of each where there is one; otherwise plan the result in its own subject:

- Broyden's method and its local superlinear convergence (65H10)

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Newton's method for minimization](../../../convex-analysis-and-variations/optimization-algorithms/newton-s-method-for-minimization/README.md)
- [Line search methods](../line-search-methods/README.md)
- [Trust-region methods](../trust-region-methods/README.md)
- [Newton's method](../newton-s-method/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 90C53, for the scope of the subject.
