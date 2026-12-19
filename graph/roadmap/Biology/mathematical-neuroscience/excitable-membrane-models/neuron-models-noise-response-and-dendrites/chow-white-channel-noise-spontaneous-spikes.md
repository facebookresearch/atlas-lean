# Chow-White exit-rate formula for spontaneous spikes from channel noise

In a Hodgkin-Huxley membrane patch with finitely many stochastic sodium channels, spontaneous action potentials occur at a rate that decays exponentially in the number of channels, given by a Kramers-type escape formula.

Let a space-clamped Hodgkin-Huxley patch have $N$ independent stochastic sodium channels with standard kinetics and deterministic other currents, at a resting state that is a stable equilibrium of the $N \to \infty$ limit. Approximate the open-channel fraction by a diffusion with variance $O(1/N)$ and reduce the voltage dynamics near rest to a one-dimensional escape problem with potential barrier $\Delta U > 0$.

**Theorem (Chow and White, 1996).** Under the hypotheses above, the rate of spontaneous action potentials satisfies, as $N \to \infty$,

$$
r(N) = A\, e^{-N \Delta U} \big(1 + o(1)\big) ,
$$

with an explicit prefactor $A > 0$ from the curvature of the reduced potential at rest and at the threshold, so spontaneous firing from channel noise is significant only for small membrane patches.

## Depends on

None.

## Proof depends on

- [Eyring–Kramers formula for reversible diffusions](../../../../Probability/large-deviations/eyring-kramers-formula/eyring-kramers-formula-rigorous-sharp-asymptotics-bovier-eckhoff-gayra.md)
- [Multivariate central limit theorem with a constructed limit](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/exists-tendsto-in-distribution-inv-sqrt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diffusion approximation of sodium-channel fluctuations near rest.
2. Reduced one-dimensional voltage escape problem and its potential.
3. Kramers escape rate and its exponential dependence on the number of channels.

## Sources

- [C. C. Chow and J. A. White, *Spontaneous action potentials due to channel fluctuations*, Biophys. J. 71 (1996), 3013-3021](<https://doi.org/10.1016/S0006-3495(96)79494-8>)
