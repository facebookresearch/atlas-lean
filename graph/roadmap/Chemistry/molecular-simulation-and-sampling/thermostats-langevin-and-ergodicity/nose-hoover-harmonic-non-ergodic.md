# Non-Ergodicity of the Nose-Hoover Thermostatted Harmonic Oscillator

For a one-dimensional harmonic oscillator coupled to a Nose-Hoover thermostat with sufficiently large thermostat mass, KAM theory produces invariant tori that confine trajectories, so the dynamics is not ergodic for the extended canonical measure.

In units with mass, frequency and $k_B T$ equal to one, let $Q > 0$ and consider the Nose-Hoover harmonic oscillator on $\mathbb{R}^3$:

$$
\dot q = p, \qquad \dot p = -q - \xi p, \qquad \dot\xi = \frac{p^2 - 1}{Q} .
$$

Its flow preserves the probability measure

$$
\mu_Q(dq\,dp\,d\xi) = \frac{\sqrt{Q}}{(2\pi)^{3/2}} \exp\!\left(-\frac{q^2 + p^2}{2} - \frac{Q\xi^2}{2}\right) dq\, dp\, d\xi .
$$

Then there exists $Q_0 > 0$ such that for every $Q > Q_0$ the flow possesses invariant two-dimensional tori, and there is a Borel set $A \subset \mathbb{R}^3$, invariant under the flow, with $0 < \mu_Q(A) < 1$. In particular, for every $Q > Q_0$ the flow is not ergodic with respect to $\mu_Q$, and time averages along trajectories starting in a set of positive $\mu_Q$-measure do not converge to canonical averages for all continuous bounded observables.

## Context

The harmonic oscillator is the standard test case showing that the Nose-Hoover thermostat can fail to generate the canonical ensemble. This theorem makes the long-observed numerical failure rigorous in the weak-coupling regime, motivating stochastic and chain modifications of the thermostat.

## Depends on

- [Canonical Invariant Measure of Nose-Hoover Dynamics](nose-hoover-invariant-measure.md)

## Proof depends on

- [Canonical Invariant Measure of Nose-Hoover Dynamics](nose-hoover-invariant-measure.md)

## Expansion

Set $\varepsilon = Q^{-1/2}$ and rescale $\xi = \varepsilon\eta$, so that the thermostat coupling is of order $\varepsilon$. Pass to action-angle variables for the oscillator, $q = \sqrt{2I}\sin\theta$, $p = \sqrt{2I}\cos\theta$, and average over the fast angle $\theta$ to obtain an integrable planar averaged system in $(I, \eta)$ with a family of periodic orbits filling an open region. Show that the time-$2\pi$ return map of the full system is a small perturbation of an integrable twist map on an annulus and verify the twist (nondegeneracy) condition for the averaged period function. Moser's twist theorem then yields invariant closed curves of the return map, hence invariant two-dimensional tori of the flow, which separate $\mathbb{R}^3$ and bound an invariant region of positive but not full measure. Prerequisites include first-order averaging with error bounds, action-angle coordinates, Moser's twist theorem for area-preserving or intersection-property maps, and the Jordan-Brouwer separation argument for tori in $\mathbb{R}^3$.

## Sources

- [F. Legoll, M. Luskin, R. Moeckel, Non-ergodicity of the Nose-Hoover thermostatted harmonic oscillator, Arch. Ration. Mech. Anal. 184 (2007) 449-463](https://doi.org/10.1007/s00205-006-0029-1)
