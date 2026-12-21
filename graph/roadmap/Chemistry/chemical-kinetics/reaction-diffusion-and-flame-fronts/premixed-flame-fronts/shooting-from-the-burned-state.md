# Shooting from the burned state

Let $f$ be an [ignition reaction](ignition-reaction.md) with threshold $\theta_i$. For every trial
speed $c\ge 0$ the [terminal problem](squared-slope-trajectories.md)

$$
y'(u)=2\bigl(c\sqrt{\max\{y(u),0\}}-f(u)\bigr),\qquad \theta_i<u<1,\qquad y(1)=0
$$

has a unique solution $y_c$ on $[\theta_i,1]$. It satisfies $y_c(u)>0$ whenever $\theta_i<u<1$.
The positivity assertion concerns the open interval, not the endpoint $\theta_i$.

## Depends on

- [Ignition reaction](ignition-reaction.md)
- [Squared-slope trajectories for an ignition front](squared-slope-trajectories.md)

## Proof depends on

- [Peano existence theorem on a cylinder](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/peano-existence-theorem-on-a-cylinder.md) for the backward initial condition.
- [Global existence under a linear growth bound](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/global-existence-under-linear-growth.md) for continuation across the temperature interval.
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) for the sign of the solution.
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for comparison of two solutions on the positive interval.

## Sources

- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for combustion reaction-diffusion-convection equations: the full range of wave speeds*](https://arxiv.org/pdf/2606.00638v1), §2, p. 3, (2.4) and the discussion up to (2.8), for the reacting interval, with $p=2$, $d=1$ and $h=0$. Accepted for Applied Mathematics Letters: [Elsevier's Crossref record](https://api.crossref.org/works/10.1016/j.aml.2026.110146), registered September 19, 2026, read December 21, 2026, assigns volume 185 (2027), article 110146.
- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for monostable reaction-diffusion-convection equations with discontinuous density-dependent coefficients*](https://arxiv.org/pdf/2601.12869v1), Journal of Mathematical Analysis and Applications 539 (2024), 128481, §4, (4.2) and Lemmas 4.1–4.3, pp. 11–14 of the linked version, for the terminal problem on a normalized interval with reaction positive throughout its interior.
