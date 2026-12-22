# Unique solvability of the adjoint Dirichlet problem

Hunter and Nachtergaele state the following claim in *Applied Analysis*, §10.3, pp. 257–258, after Example 10.13 and before (10.25) (not read; unverified).

Let $I=[0,1]$, let $a\in C^2(I;\mathbb R)$ be strictly positive, $b\in C^1(I;\mathbb C)$, and $c\in C(I;\mathbb C)$. Consider the differential expressions

$$
Au=au''+bu'+cu,\qquad A^*v=(av)''-(\overline b v)'+\overline c v.
$$

Impose zero values at both endpoints on each unknown. Suppose $Au=0$ has no nonzero $C^2(I;\mathbb C)$ solution with those boundary values. Then for each $h\in C(I;\mathbb C)$ there is exactly one $v\in C^2(I;\mathbb C)$ satisfying

$$
A^*v=h,\qquad v(0)=v(1)=0.
$$

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Dirichlet realization of a second-order ordinary differential expression](../green-functions-for-dirichlet-problems/second-order-dirichlet-realization.md)
- [Formal adjoint of a second-order expression on an interval](../formal-adjoints-and-endpoint-conditions/formal-adjoint-of-a-second-order-interval-expression.md), with $a$ real and the bar denoting complex conjugation.

## Proof depends on

- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md) for expanding $A^*$ in the interior of $I$.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md) for nonzero homogeneous solutions with data at opposite endpoints.
- [Independence of solutions vanishing at opposite endpoints](../green-functions-for-dirichlet-problems/independence-at-opposite-endpoints.md)
- [Nonvanishing of the Wronskian of independent solutions](../green-functions-for-dirichlet-problems/nonvanishing-wronskian-of-solutions.md)
- [Two-solution formula for the Dirichlet Green function](../green-functions-for-dirichlet-problems/two-solution-dirichlet-green-formula.md) for $A$ and then for $A^*$.
- [Dirichlet solution from a classical Green function](../green-functions-for-dirichlet-problems/green-integral-solution.md) for continuous forcing in each problem.
- [Green boundary form for a second-order expression on an interval](../formal-adjoints-and-endpoint-conditions/green-boundary-form-for-a-second-order-interval-expression.md) with both functions zero at the endpoints.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) for the pairing of continuous functions on $I$.
- [Strict comparison of interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/strict-comparison-of-interval-integrals.md) for the zero function and $|v|^2$ on $[0,1]$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=15), §10.3, the argument beginning after Example 10.13 on p. 257 and ending immediately before (10.25) on p. 258 (not read; unverified); §10.2, Proposition 10.8, (10.4)–(10.6), pp. 249–251, and the adjoint endpoint condition on p. 251 (not read; unverified); §10.3, Proposition 10.12 and (10.19)–(10.23), pp. 255–256 (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`HasDerivWithinAt.mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L249) and [`HasDerivWithinAt.star`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Star.lean#L41) for product and conjugation rules at the endpoints, and [`ContDiffOn.derivWithin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Deriv.lean#L64) and [`uniqueDiffOn_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/TangentCone/Real.lean#L100) for regularity of interval derivatives.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Complex.conj_mul'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Basic.lean#L357) and [`intervalIntegral.integral_ofReal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L857) for identifying the self-pairing with the real integral of the squared norm.
