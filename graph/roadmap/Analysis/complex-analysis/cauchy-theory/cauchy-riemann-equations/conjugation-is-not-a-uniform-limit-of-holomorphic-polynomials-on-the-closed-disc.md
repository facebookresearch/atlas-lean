# Conjugation is not a uniform limit of holomorphic polynomials on the closed disc

Write $z=x+iy$ and let $K=\{z\in\mathbb C:|z|\le 1\}$. Every continuous $f:K\to\mathbb C$ can be approximated uniformly on $K$ by polynomials $Q(x,y)$ with complex coefficients. In contrast, if polynomials $P_n(z)$ in the single complex variable converge uniformly to $f$ on $K$, then $f$ is holomorphic on the open unit disc.

In particular, $z\mapsto\bar z$ is itself the coordinate polynomial $x-iy$, but no sequence of polynomials in $z$ alone converges uniformly to it on $K$.

## Depends on

- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md): the approximation set includes the boundary circle.
- [Holomorphic function](holomorphic-function.md): the differentiability conclusion concerns only the interior.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): $P(z)$ has complex coefficients and uses nonnegative integer powers of $z$ alone.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): uniform convergence means that the supremum of the error on the closed disc tends to zero.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the closed unit disc in the Euclidean plane is compact.
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): the coordinate polynomials contain constants, separate points by $x$ or $y$, and are closed under conjugation because both coordinates are real.
- [Derivative of a polynomial function via formal partial derivatives](../../../approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md): applied with one complex variable, polynomial evaluation is holomorphic; applied in real coordinates it also gives continuity of the real and imaginary parts of $Q$.
- [Locally uniform limits of holomorphic functions are holomorphic](../locally-uniform-limit-of-holomorphic.md): uniform convergence on the closed disc gives locally uniform convergence on the open disc.
- [Complex conjugation is nowhere complex-differentiable](not-differentiable-at-conj.md): conjugation fails the necessary interior holomorphy condition.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=208), v1.10 (November 5, 2026), §9.1, Example 9.1.1, printed p. 208.
