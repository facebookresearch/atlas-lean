# Drift velocity, mobility and conductivity in the relaxation-time model

In the relaxation-time model, a particle of mass $m$ whose velocity is randomised by collisions at mean intervals $\tau$ acquires under a constant force $F$ the mean drift velocity $v_d = F\tau/m$; its mobility is $\mu = \tau/m$, and $n$ carriers of charge $q$ per unit volume give conductivity $\sigma = nq^2\tau/m$.

**Model.** Collisions occur at the times of a Poisson process of rate $1/\tau$, $\tau>0$; the velocities right after the collisions are independent of the collision times (in particular of the following flight times) and have mean zero, with $\mathbb E|\text{velocity}|$ bounded (for instance, independent and identically distributed with mean zero and finite mean speed); between collisions the particle accelerates at $F/m$. **Definitions and consequences.** In the stationary regime the mean velocity is

$$v_d = \frac{F}{m}\,\mathbb E[\text{time since last collision}] = \frac{F\tau}{m},$$

so the mechanical mobility is the coefficient $\mu=\tau/m$ in $v_d=\mu F$ for every constant force, including $F=0$. For a nonzero scalar force, this also gives $\mu=v_d/F$. In an electric field $E$ with $F=qE$, the current density $j=nqv_d$ obeys Ohm's law $j=\sigma E$ with $\sigma=nq^2\tau/m$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For a stationary Poisson process the backward recurrence time (age since the last event) is exponential with mean $\tau$, not $\tau/2$: a randomly chosen instant falls preferentially in long intervals. The velocity at that instant is the velocity right after the last collision plus $(F/m)$ times the age; the first term has mean zero because the reset velocities are independent of the collision times, so the mean is $(F/m)\tau = v_d$. Mean zero alone is not enough: the flight interval covering a fixed instant is length-biased, so a reset velocity correlated with the flight time it begins, such as $c\,\mathrm{sgn}(L-\tau\ln2)$ for a flight time $L$ (which has mean zero), would add $c\ln2$ to the mean velocity. The model is linear in $F$ and neglects any change of $\tau$ with the drift.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 43-3 and 43-4, Eqs. (43.13)–(43.15) for drift and mechanical mobility and Eqs. (43.16)–(43.20) for current and conductance ($j=I/A$, $E=V/b$): [Chapter 43](https://www.feynmanlectures.caltech.edu/I_43.html).
