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

## Expansion

Specify the two copies of the half-line, the test functions with separate
limits at infinity and the laws of the two processes. Set up measurable
path integrals on the corresponding time intervals and justify their
integrability using the exponential discount.

## Depends on

- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)
- [Snapping out Brownian motion](snapping-out-brownian-motion.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [An integrable function](../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Integration factors through the L¹ class](../../../../MeasureTheory/integration/bochner-integration-and-integrability/the-bochner-integral-via-l/integration-factors-through-the-l-class.md)

## Proof depends on

- [Integrability of a decaying exponential on a half-line](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md)

## Sources

- Antoine Lejay, [*The snapping out Brownian motion*](https://arxiv.org/abs/1606.08230v1), IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §1, p. 3 for the split origin; §2, pp. 4–5, the killing time before (6), the resolvent definition and (7); §4, Definition 1, p. 6.
