# Uniqueness from a one-sided Laplace transform on a real ray

Let $f,g:[0,\infty)\to\mathbb R$ be piecewise continuous and of exponential order. Suppose that, for some $C\in\mathbb R$ and every real $s>C$, the two integrals converge and satisfy

$$\int_0^\infty e^{-st} f(t)\,dt=\int_0^\infty e^{-st}g(t)\,dt.$$

Then $f(t)=g(t)$ at every $t\ge0$ where both functions are continuous, with continuity at $0$ understood from the right. In particular, if both are continuous on the half-line, the transforms determine their values at **every** $t\ge0$. The piecewise-continuous case does not determine the value assigned at a jump.

## Depends on

- [Exponential order at positive infinity](exponential-order-at-positive-infinity.md)
- [Piecewise Continuous On Nonneg](../../../control-theory/optimal-robust-and-adaptive-control/adaptive-control/piecewise-continuous-on-nonneg.md): on compact time intervals the possible discontinuities are finite and the one-sided limits are finite.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity is relative to the nonnegative time domain.
- [Laplace transform with a given value](../laplace-transform/has-laplace.md): equality concerns the values of convergent transforms, not values assigned to divergent integrals.

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): linearity for integrable functions.
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): pass between integrable nonnegative real functions and nonnegative integrals.
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): the Laplace integrals for the positive and negative parts of an exponentially weighted difference.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): compare the two finite measures using the transform values at a common shift of the nonnegative integers.
- [Agreement almost everywhere from finite-mass tests](../../../../MeasureTheory/integration/bochner-integration-and-integrability/equal-set-integrals-determine-an-integrable-func/agreement-almost-everywhere-from-finite-mass-tes.md): equality of the measures gives equal integrals of their integrable densities on every Borel set of finite Lebesgue measure.
- [Lebesgue measure of an open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md): positivity on nonempty relatively open sets of the half-line, including neighborhoods of zero.
- [Almost-everywhere properties hold on a dense set for measures positive on open sets](../../../../MeasureTheory/measures/regular-measures/almost-everywhere-properties-hold-on-a-dense-set.md): the agreement set is dense in the relative topology, so only continuity at the point in question is needed.

## Related topics

- [Uniqueness of the Laplace transform](eq-of-laplace-eq-of-bounded-on-strips.md): a bilateral uniqueness result from a common entire function on opposite half-planes.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=297), sixth edition, version 6.12 (11 December 2026), §6.1.2, Theorem 6.1.3 and the following paragraph, p. 297: uniqueness for continuous functions and the qualification at discontinuities. See §6.1.1, p. 294, for the one-sided integral and §6.1.2, p. 296, for exponential order.
- Earlier PDF credit: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, sixth edition, version 6.11, §6.1.1, p. 294, and §6.1.2, pp. 296–297, Theorem 6.1.3 and the following paragraph (not read; unverified).
