# The solenoidal dual primitive from the time average

Let $U\subseteq\mathbb R^2$ be bounded and open with Lipschitz boundary.
Let $V$ and $H$ be the closures of the smooth compactly supported
divergence-free vector fields in $H^1_0(U;\mathbb R^2)$ and
$L^2(U;\mathbb R^2)$, respectively. Give $V$ the gradient norm and $H$
the $L^2$ norm. Write $V'$ for the continuous real dual of $V$ and
$J:H\to V'$ for the map $Jx(v)=(x,v)_H$.

Fix $T>0$, $z\in L^2(0,T;V)$ and $g\in L^2(0,T;V')$. Suppose that for
all $v\in V$ and $\eta\in C_c^\infty(0,T)$,

$$
-\int_0^T (z(r),v)_H\,\eta'(r)\,dr
=\int_0^T\langle g(r),v\rangle\,\eta(r)\,dr.
$$

Put $m=T^{-1}\int_0^T Jz(r)\,dr$. The unique continuous representative
$Z:[0,T]\to V'$ of $Jz$ is given at every $t\in[0,T]$ by

$$
Z(t)=m+\frac1T\left(\int_0^t r g(r)\,dr
                -\int_t^T (T-r)g(r)\,dr\right).
$$

In particular, $Z(t)-Z(s)=\int_s^t g(r)\,dr$ for $0\le s\le t\le T$,
and the deviation from the time average satisfies

$$
\|Z(t)-m\|_{V'}\le
\sqrt{\frac{t^3+(T-t)^3}{3T^2}}\,\|g\|_{L^2(0,T;V')}.
$$

This identifies the endpoint values in $V'$ without assuming that the
endpoint values of the original $L^2$ class have been chosen.

## Depends on

- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Hölder's inequality for nonnegative functions](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Expansion

Separate the common null set for the dual equality from the evaluation
of the weighted integrals at the endpoints.

## Sources

The formula and estimate are derived here for the
[divergence-free spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md).
