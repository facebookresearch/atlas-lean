# Solenoidal Lions–Magenes continuity and energy identity

Let $U\subseteq\mathbb R^2$ be bounded and open with Lipschitz boundary. Write $V\subseteq H$ for the closures of smooth compactly supported divergence-free fields in $H^1_0$ and $L^2$, respectively. Use the gradient norm on $V$, the $L^2$ norm on $H$ and the dual norm on $V'$. Identify $x\in H$ with the functional $v\mapsto (x,v)_H$ on $V$.

Let $T>0$. Suppose $z\in L^2(0,T;V)$ has weak time derivative $g\in L^2(0,T;V')$: for each $v\in V$ and $\eta\in C_c^\infty(0,T)$,

$$
-\int_0^T (z(r),v)_H\,\eta'(r)\,dr
=\int_0^T\langle g(r),v\rangle\,\eta(r)\,dr.
$$

Then $z$ has a unique representative in $C([0,T];H)$. For this representative and every $0\le s\le t\le T$,

$$
\begin{aligned}
(z(t)-z(s),v)_H&=\int_s^t\langle g(r),v\rangle\,dr \qquad(v\in V),\\
\|z(t)\|_H^2-\|z(s)\|_H^2&=2\int_s^t\langle g(r),z(r)\rangle\,dr.
\end{aligned}
$$

## Depends on

- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The solenoidal dual primitive from the time average](dual-primitive-from-the-time-average.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Hölder's inequality for nonnegative functions](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Related topics

- [Lions–Magenes continuity and energy identity for scalar Bochner–Sobolev spaces](../parabolic-galerkin-regularity-and-semigroups/bochner-sobolev-lions-magenes-continuity.md)

## Expansion

Show that the continuous $V'$-valued primitive takes values in the image of $H$ even at the endpoints, and that its lift is continuous in the $H$ norm. Establish the energy identity for this lift.

## Sources

- [Divergence-free spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md), for the spaces and inner products only. The continuity and energy identities for these spaces are derived here.
