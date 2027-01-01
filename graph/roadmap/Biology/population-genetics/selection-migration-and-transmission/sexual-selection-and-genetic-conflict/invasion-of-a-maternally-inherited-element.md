# Invasion and loss in a specified maternal-transmission model

Consider a deterministic discrete-generation population.
An infected mother transmits an element to fraction $1-\mu$ of her viable
offspring, with $0\le\mu<1$; an uninfected mother never transmits it.
Let $w_I,w_U>0$ be the reproductive weights of infected and uninfected
females. Assume an infection-independent daughter fraction, no other
infection-dependent survival between the frequency census and reproduction,
and no paternal contribution to these reproduction/transmission rules.
For female infection frequency $c\in[0,1]$ the next frequency is

$$F(c)=\frac{(1-\mu)w_Ic}{w_Ic+w_U(1-c)}.$$

Put $A=(1-\mu)w_I$ and $B=w_I-w_U$.
The map preserves $[0,1]$, and its multiplier at zero is $A/w_U$.
Thus strict invasion from sufficiently small positive frequency occurs
exactly when $A>w_U$; the absent state $c=0$ itself stays absent.
The complete deterministic limits are:

- If $\mu>0$ and $A>w_U$, every $c_0>0$ converges monotonically,
  without overshoot, to the unique interior fixed point
  $c_*=(A-w_U)/(w_I-w_U)$.
- If $\mu>0$ and $A\le w_U$, every $c_0>0$ decreases to zero.
  Equality is a critical, still losing case, not strict invasion.
- If $\mu=0$ and $w_I>w_U$, every $c_0>0$ tends to one.
- If $\mu=0$ and $w_I<w_U$, every $c_0<1$ tends to zero, but
  $c_0=1$ stays one: without transmission failure no uninfected offspring
  can appear in an all-infected population.
- If $\mu=0$ and $w_I=w_U$, every frequency is fixed.

Male phenotypes drop out **under the specified paternal-independent
reproduction rules**, not merely because males fail to transmit the
element. Paternal fertility effects, mating effects or cytoplasmic
incompatibility can change the recurrence and are outside this model.

## Depends on

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)
- [A derivative vector at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Convergence to a real limit](../../../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md)

## Proof depends on

- [Successor criterion for monotone or antitone sequences](../../../../Order/ordered-sets/monotone-functions-maxima-and-minima/monotone-sequences/monotone-or-antitone-nat-iff.md)
- [Frequency bounds and endpoints under maternal transmission](maternal-transmission-bounds.md)
- [Derivative and monotonicity of the maternal-transmission map](maternal-transmission-monotonicity.md)
- [Fixed points and frequency change under maternal transmission](maternal-transmission-fixed-points.md)
- [Algebraic loss at the maternal-transmission threshold](maternal-transmission-critical-loss.md)
- [Convergence criterion for monotone real sequences](../../../../Analysis/sequences-and-series/limits-of-real-sequences/monotone-convergence.md)
- [A function with a derivative at a point is continuous there](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [The fittest present type goes to fixation under repeated selection](../../haploid-selection-and-multiplicative-fitnesses/tendsto-iterate-select-pi-single.md) (perfect transmission, unequal weights)

## Sources

- The invasion criterion and all limit cases are derived here for the
  stated recurrence. Cytoplasmic incompatibility requires a separate
  paternal-dependent model.
