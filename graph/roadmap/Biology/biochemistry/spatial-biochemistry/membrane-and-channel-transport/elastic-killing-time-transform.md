# Laplace transform of the killing time of elastic Brownian motion

Let $y\ge 0$ and $\kappa>0$. For elastic Brownian motion with parameter
$\kappa$ started at $y$, write $R$ for the reflected motion and $L$ for
its symmetric boundary local time, with normalization

$$
L_t=\lim_{\varepsilon\downarrow 0}\frac{1}{2\varepsilon}
\int_0^t \mathbf 1_{\{R_s<\varepsilon\}}\,ds.
$$

Let $\xi$ have the exponential law of rate $\kappa$, independently of the
driving Brownian motion. Set $\zeta=\inf\{t>0:L_t\ge\xi\}$, with
$\inf\varnothing=\infty$. For every $\alpha>0$, taking the discount to
be zero at infinity,

$$
\mathbb E_y[e^{-\alpha\zeta}]
=\frac{\kappa}{\kappa+\sqrt{2\alpha}}\,e^{-y\sqrt{2\alpha}}.
$$

## Depends on

- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)
- [Exponential law](../../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Restriction of standard Brownian motion to nonnegative times](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/standard-brownian-law/is-brownian-real.md)
- [Strong Markov property of Brownian motion](../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Joint continuity of Brownian local time](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/trotter-jointly-continuous-brownian-local-time.md)
- [Occupation-times density formula for Brownian motion](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/occupation-times-density-formula.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/inverse-local-time-as-half-stable-subordinator.md)
- [Iterated expectation for independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/integral-comp-eq-integral-integral-of-in.md)
- [Integrals against the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-exp-measure-eq-set-integral.md)
- [Integral of a decaying exponential on a half-line](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-exponential-on-a-half-line.md)

## Sources

- Antoine Lejay, *The snapping out Brownian motion*, IMS electronic reprint, arXiv:1606.08230v1 (27 June 2016), §2, pp. 4–5, (6)–(7); §4, Definition 1, p. 6, and proof of Proposition 1, p. 7, (8).
