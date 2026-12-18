# Pseudo-second-order sorption kinetics

The pseudo-second-order uptake is $q_t = k_2q_e^2t/(1 + k_2q_et)$, the curve from $q_0 = 0$ that grows at the imposed rate $k_2(q_e - q_t)^2$.

The pseudo-second-order uptake is the function

$$
q_t = \frac{k_2q_e^2t}{1 + k_2q_et},
$$

defined for all real $q_e$, $k_2$ and $t$, with the value $0$ where the denominator vanishes. In a batch sorption
experiment it is used with a positive plateau parameter $q_e > 0$ in a fixed uptake unit, rate constant $k_2 > 0$ (one divided by uptake times time) and elapsed time $t \ge 0$, where the denominator is positive; the formula itself imposes none of
these restrictions. There it is the uptake that starts at zero and grows at the rate $dq_t/dt = k_2(q_e - q_t)^2$.

## Remarks

The rate law is a kinetic model imposed on the uptake curve, not derived from a sorption mechanism. Its properties
are stated on their own pages:

- the uptake [starts at zero](../pso-uptake-zero.md) with
  [initial slope $k_2q_e^2$](../has-deriv-at-pso-uptake-zero.md), and
  [satisfies the rate law wherever $1 + k_2q_et \ne 0$](../has-deriv-at-pso-uptake.md);
- on the half-line $t\geq 0$, with $q_e,k_2>0$, it is the [unique solution from $q_0 = 0$ among those staying below
  $q_e$](../pso-uptake-unique.md), [stays nonnegative and below $q_e$](../pso-uptake-bounds.md),
  [increases strictly](../pso-uptake-strict-mono-on.md), [tends to $q_e$](../tendsto-pso-uptake.md) and
  [reaches $q_e/2$ at $t = 1/(k_2q_e)$](../pso-uptake-half-time.md);
- for $q_e, k_2, t > 0$ an observation $q$ equals the uptake exactly when $q \ne 0$ and
  [it lies on the line](../pso-uptake-eq-iff-linear-plot.md) $t/q = 1/(k_2q_e^2) + t/q_e$, and a positive slope
  $s$ and intercept $i$ of that line [determine the parameters](../pso-parameters-iff.md): they are the line's
  coefficients exactly when $q_e = 1/s$ and $k_2 = s^2/i$.

## Context

Undergraduate level. In the source both $q_e$ and $k_2$ are computed from the slope and intercept of $t/q_t$
against $t$, so the $q_e$ of a pseudo-second-order fit is a fitted plateau of the model curve: the stationary value
at which the rate vanishes, approached without being reached at any finite time. Better pseudo-second-order fits are
commonly read as chemisorption-limited uptake in frameworks; the fit alone does not establish the mechanism. For $k_2q_e\ne0$, as a function of time the uptake is also a [Michaelis–Menten saturation curve](../pso-uptake-eq-mm-rate.md), a rational
identity that identifies no mechanism.

## Sources

- S. Gazvineh, M. Adeli and M. Nemati, "Metal-organic frameworks with linear and branched polyol backbones for dye removal", *Scientific Reports* (2026), [doi.org](https://doi.org/10.1038/s41598-026-37325-0), Eqn (4), with $k_2$ the pseudo-second-order rate constant and plots of $t/q_t$ against time used to calculate $q_e$ and $k_2$.
