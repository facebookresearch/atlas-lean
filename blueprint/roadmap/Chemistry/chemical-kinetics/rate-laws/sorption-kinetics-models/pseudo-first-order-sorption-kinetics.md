# Pseudo-first-order sorption kinetics

The pseudo-first-order (Lagergren) uptake is $q_t = q_e(1 - e^{-k_1t})$, the curve from $q_0 = 0$ that grows at the imposed rate $k_1(q_e - q_t)$.

The Lagergren uptake is the function

$$
q_t = q_e\left(1 - e^{-k_1t}\right),
$$

defined for all real $q_e$, $k_1$ and $t$. In a batch sorption experiment it is used with a positive plateau parameter
$q_e > 0$ in a fixed uptake unit, rate constant $k_1 > 0$ (inverse time) and elapsed time $t \ge 0$; the formula
itself imposes none of these restrictions. It is the uptake that starts at zero and grows at a rate proportional to
the remaining capacity, $dq_t/dt = k_1(q_e - q_t)$.

## Remarks

The rate law is a kinetic model imposed on the uptake curve, not derived from a sorption mechanism. Its properties
are stated on their own pages:

- the uptake [starts at zero](../pfo-uptake-zero.md), [satisfies the rate law](../has-deriv-at-pfo-uptake.md) and is
  [its unique solution from $q_0 = 0$](../pfo-uptake-unique-within.md) for $t \ge 0$;
- for $q_e, k_1 > 0$ it [stays nonnegative and below $q_e$](../pfo-uptake-bounds.md) at every $t \ge 0$ and
  [tends to $q_e$ as $t \to \infty$](../tendsto-pfo-uptake.md);
- for $q_e > 0$ the remaining capacity obeys the [linear form](../log-sub-pfo-uptake.md)
  $\ln(q_e - q_t) = \ln q_e - k_1t$, with both logarithms taken of values in the same uptake unit, and an
  observation $q < q_e$ lies on the curve exactly when it
  [satisfies that linear form](../eq-pfo-uptake-iff-log.md).

## Context

Undergraduate level. With the pseudo-second-order model, this is the routine kinetic analysis in dye and metal-ion
uptake studies on metal–organic frameworks. Within the model the rate vanishes only at $q_t = q_e$, the stationary
value the curve approaches without reaching it at any finite time; the source reads $q_e$ as the adsorption capacity
at equilibrium, which the kinetic model itself does not determine. Fitting the linear form needs $q_e$ fixed in
advance or estimated iteratively, so it is not an unconditional two-parameter linear regression, and a good fit is a
descriptive statement, not a mechanism.

## Expansion

This sorption model is distinct from the [pseudo-first-order approximation](../pfo-sol.md) of a bimolecular reaction
with one reagent in excess.

## Sources

- S. Gazvineh, M. Adeli and M. Nemati, "Metal-organic frameworks with linear and branched polyol backbones for dye removal", *Scientific Reports* (2026), [doi.org](https://doi.org/10.1038/s41598-026-37325-0), Eqn (3), with $q_e$ and $q_t$ the adsorption capacities at equilibrium and at time $t$ and $k_1$ the pseudo-first-order rate constant.
