# Speed selection for the ignition trajectory

Let $f$ be an [ignition reaction](ignition-reaction.md) with threshold $\theta_i$. There is exactly one
speed $c_*>0$ for which the [squared-slope equation](squared-slope-trajectories.md) admits a positive
connection: a solution vanishing at $0$ and $1$ and positive throughout $(0,1)$. At that speed the
connection is unique. The speed satisfies

$$
c_*\le \frac{1}{\theta_i}\left(2\int_0^1 f(u)\,du\right)^{1/2}.
$$

## Depends on

- [Ignition reaction](ignition-reaction.md)
- [Squared-slope trajectories for an ignition front](squared-slope-trajectories.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for the real integral with respect to Lebesgue measure.

## Proof depends on

- [Shooting from the burned state](shooting-from-the-burned-state.md) for the trajectory at each trial speed.
- [Dependence of the burned-state trajectory on speed](dependence-of-the-trajectory-on-speed.md) for continuity and ordering of the shots.
- [The cold part of an ignition trajectory](the-cold-part-of-the-trajectory.md) for the required value at ignition.
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) for the estimates at zero and large speeds.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) for the transition between the two shooting regimes.

## Sources

- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for combustion reaction-diffusion-convection equations: the full range of wave speeds*](https://arxiv.org/pdf/2606.00638v1), §2, (2.1), and §4, Theorem 4.1, (4.2)–(4.3), Lemma 4.1 and the shooting argument (4.7)–(4.10), pp. 5–6, with $p=2$, $d=1$ and $h=0$. Accepted for Applied Mathematics Letters: [Elsevier's Crossref record](https://api.crossref.org/works/10.1016/j.aml.2026.110146), registered September 19, 2026, read December 21, 2026, assigns volume 185 (2027), article 110146.
