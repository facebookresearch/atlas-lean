# Discounted occupation for the elastic and snapping out processes

Fix $\kappa>0$ and $\alpha>0$. On the disjoint half-lines
$G=(-\infty,0^-]\cup[0^+,\infty)$ take a bounded real function $f$
continuous on each half-line and tending to zero at both infinities.
For $x\in G$ let $X$ be snapping out Brownian motion from $x$ with
parameter $\kappa$. Let $Z$ be elastic Brownian motion with that parameter
on the side of $x$, reflected into the negative half-line if $x$ is on
that side. The labels on the two origins determine the starting side there.

For $Z$, write $L$ for the symmetric local time of the reflected motion
at the boundary and $\xi$ for the independent exponential threshold of
rate $\kappa$. Its killing time is
$\zeta=\inf\{t>0:L_t\geq\xi\}$. Define the two resolvents by

$$
G^{\mathrm{el}}_\alpha f(x)=\mathbb E_x\!\left[\int_0^\zeta e^{-\alpha s}f(Z_s)\,ds\right],
\qquad
G_\alpha f(x)=\mathbb E_x\!\left[\int_0^\infty e^{-\alpha s}f(X_s)\,ds\right].
$$

The time integrals use Lebesgue measure. Each expectation is integration
against the law of the indicated process started at $x$. The first integral
uses only times before killing, so no value of $f$ at the cemetery point
is needed.

## Depends on

- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)
- [Snapping out Brownian motion](snapping-out-brownian-motion.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous maps tending to zero at infinity](../../../../Topology/function-spaces/continuous-functions-vanishing-at-infinity/continuous-maps-tending-to-zero-at-infinity.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [An integrable function](../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Integration factors through the L¹ class](../../../../MeasureTheory/integration/bochner-integration-and-integrability/the-bochner-integral-via-l/integration-factors-through-the-l-class.md)

## Proof depends on

- [Continuity out of a disjoint union](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuity-out-of-a-disjoint-union.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Pointwise limits of measurable functions are measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Strict comparison of measurable maps](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-strict-comparison.md)
- [Measurability of a constant indicator](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/constant-indicator.md)
- [Measurability of a nonnegative parameter integral](../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/measurability-of-a-nonnegative-parameter-integral.md)
- [Integrability of a decaying exponential on a half-line](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md)
- [Integral of a decaying exponential on a half-line](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-exponential-on-a-half-line.md)
- [A global big-O bound preserves integrability](../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Constant functions are integrable on a finite measure space](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)

## Sources

- Antoine Lejay, [*The snapping out Brownian motion*](https://arxiv.org/abs/1606.08230v1), IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §1, p. 3 for the split origin; §2, pp. 4–5, the killing time before (6), the resolvent definition and (7); §4, Definition 1, p. 6.
