# Incidence slope at a SEIRS endemic equilibrium

Consider the [SEIRS model with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md). Let $N$ be the constant population and $f(S,I,N)$ the incidence, independent of the exposed population $E$. Let $\mu$, $\delta$ and $\alpha$ be the birth and death, recovery and loss-of-immunity rates, and let $\theta$ be the coefficient of $E$ in the equation for $\dot I$. Assume the general-incidence hypotheses of that model.

Let $Q^*=(S^*,E^*,I^*)$ be a positive endemic equilibrium: $S^*,E^*,I^*>0$, and all three right-hand sides of the reduced SEIRS equations vanish there. Then

$$
f_I(S^*,I^*,N)\le\frac{\theta+\mu}{\theta}(\delta+\mu).
$$

Equality implies

$$
f_{II}(S^*,I,N)=0\qquad\text{for every }I\in(0,I^*).
$$

Here $f_I$ and $f_{II}$ denote the first and second partial derivatives with respect to $I$.

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md).

## Proof depends on

- [Incidence slope at a SIRS endemic equilibrium](sirs-endemic-incidence-slope-bound.md), Lemma 3.1. Section 3.2, pp. 119–120, explicitly omits the proof of Lemma 3.7 because it is the same as the proof of Lemma 3.1.
- Section 3.2, pp. 119–120: the SEIRS endemic-equilibrium incidence equality preceding Lemma 3.7.

## Expansion

- Resolve the parameter conventions named in the SEIRS definition, including the denominator $\theta$.
- Account for the adaptation of Lemma 3.1's mean value theorem steps to the SEIRS equilibrium incidence equality, including the necessary zero-curvature condition.
- Complete the proof obligations inherited from Lemma 3.1.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.2, pp. 119–120, Lemma 3.7, the preceding equilibrium equalities and the omitted-proof explanation following Lemma 3.8; Section 3.1, p. 116, Lemma 3.1. <https://doi.org/10.1093/imammb/dqi001>
