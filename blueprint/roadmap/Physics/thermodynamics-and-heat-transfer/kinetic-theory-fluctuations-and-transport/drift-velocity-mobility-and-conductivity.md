# Drift velocity, mobility and conductivity in the relaxation-time model

In the relaxation-time model, a particle of mass $m$ whose velocity is randomised by collisions at mean intervals $\tau$ acquires under a constant force $F$ the mean drift velocity $v_d = F\tau/m$; its mobility is $\mu = \tau/m$, and $n$ carriers of charge $q$ per unit volume give conductivity $\sigma = nq^2\tau/m$.

**Model.** Collisions occur at the times of a Poisson process of rate $1/\tau$, $\tau>0$; right after each collision the velocity has mean zero, independently of the past; between collisions the particle accelerates at $F/m$. **Definitions and consequences.** In the stationary regime the mean velocity is

$$v_d = \frac{F}{m}\,\mathbb E[\text{time since last collision}] = \frac{F\tau}{m},$$

the mobility is $\mu = v_d/F = \tau/m$, and in a field $E$ with $F = qE$ the current density $j = nqv_d$ obeys Ohm's law $j = \sigma E$ with $\sigma = nq^2\tau/m$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For a stationary Poisson process the backward recurrence time (age since the last event) is exponential with mean $\tau$, not $\tau/2$: a randomly chosen instant falls preferentially in long intervals. The velocity at that instant has mean $(F/m)$ times the age, which gives $v_d$. The model is linear in $F$ and neglects any change of $\tau$ with the drift.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 43-3 and 43-4: [Chapter 43](https://www.feynmanlectures.caltech.edu/I_43.html).
