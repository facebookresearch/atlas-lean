# Dependence of the burned-state trajectory on speed

For an [ignition reaction](ignition-reaction.md) $f$ with threshold $\theta_i$, suppose that for
each $c\ge 0$ the function $y_c$ solves the [terminal problem](squared-slope-trajectories.md) at speed $c$.
If $0\le c_1<c_2$, then

$$
y_{c_1}(u)>y_{c_2}(u)\qquad(\theta_i<u<1).
$$

On the closed interval $[\theta_i,1]$ the comparison is $y_{c_1}\ge y_{c_2}$. For every $c_0\ge 0$,
the dependence on speed is continuous in the uniform norm:

$$
\lim_{c\to c_0,\ c\ge 0}\ \sup_{\theta_i\le u\le 1}|y_c(u)-y_{c_0}(u)|=0.
$$

## Depends on

- [Ignition reaction](ignition-reaction.md)
- [Squared-slope trajectories for an ignition front](squared-slope-trajectories.md)

## Proof depends on

- [Shooting from the burned state](shooting-from-the-burned-state.md) for positivity and uniqueness at a fixed speed.
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for comparison on the reacting interval.
- [Arzelà–Ascoli for curves on a compact interval](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/arzela-ascoli-for-curves-on-a-compact-interval.md) for compactness as the speed varies.
- [Integral of a derivative](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) and [derivative of an interval integral](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) for the integral form of the terminal problem.

## Sources

- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for combustion reaction-diffusion-convection equations: the full range of wave speeds*](https://arxiv.org/pdf/2606.00638v1), §2, p. 3, (2.4)–(2.5), with $p=2$, $d=1$ and $h=0$, for continuous dependence and strict ordering where both trajectories are positive. Accepted for Applied Mathematics Letters: [Elsevier's Crossref record](https://api.crossref.org/works/10.1016/j.aml.2026.110146), registered September 19, 2026, read December 21, 2026, assigns volume 185 (2027), article 110146.
- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for monostable reaction-diffusion-convection equations with discontinuous density-dependent coefficients*](https://arxiv.org/pdf/2601.12869v1), Journal of Mathematical Analysis and Applications 539 (2024), 128481, §4, Lemmas 4.4–4.5 and Corollary 4.1, pp. 14–15 of the linked version, for uniform convergence and the closed-interval comparison on the normalized reacting interval.
