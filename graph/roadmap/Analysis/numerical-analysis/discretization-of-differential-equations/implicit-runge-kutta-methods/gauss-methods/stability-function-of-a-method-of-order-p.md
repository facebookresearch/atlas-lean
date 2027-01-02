# The stability function of a method of order p approximates the exponential

Let an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) have [order](order-of-a-runge-kutta-method.md) at least $p$ and let $R$ be its [stability function](../stability-function-of-a-runge-kutta-method.md). Then

$$
R(z)-e^z=O(z^{p+1})\qquad(z\to0,\ z\in\mathbb C).
$$

## Depends on

- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md)
- [Eventual domination by one constant](../../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Stage solutions near the initial state](stage-solutions-near-the-initial-state.md): use $k=1$ for the scalar field $f(t,y)=y$ to obtain stages tending to $1$.
- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md): items 1 and 2, for the test step and the polynomial numerator.
- [Derivative of the real exponential](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md)
- [Vanishing solutions of scalar linear equations](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-zero-of-has-deriv-at-eq-mul.md): apply to the difference of solutions.
- [Complex exponential in real coordinates](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Value of the complex exponential at zero](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): $Q(z)=\det(I-zA)$ is a polynomial with $Q(0)=1$.
- [A polynomial as a continuous function](../../../../../Topology/function-spaces/polynomial-functions-as-continuous-functions/a-polynomial-as-a-continuous-function.md)
- [Evaluating the formal derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md): polynomials are holomorphic.
- [Product rule for holomorphic functions](../../../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md)
- [Derivative of a difference](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/derivative-of-a-difference.md)
- [A positive real bound for a holomorphic germ](a-positive-real-bound-for-a-holomorphic-germ.md): use $F(z)=P(z)-Q(z)e^z$ with $R=P/Q$.

## Expansion

Check the statement against the source on stability functions credited below, with an exact theorem and page. Use the real test equation $y'=y$ from $y(0)=1$. Multiply the positive-step error by $Q(h)$ before extending the estimate to complex arguments, then divide on a disc where $|Q|$ is bounded away from zero.

## Sources

The main result is derived here. The stability function is that of the [page linked above](../stability-function-of-a-runge-kutta-method.md), and the following source is credited for the subject only.

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.3, on the stability function of implicit Runge–Kutta methods (not read; unverified).
