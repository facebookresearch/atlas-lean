# SEIR endemic global stability with separable concave incidence

**Theorem (Korobeinikov and Maini, Theorem 4.1(i), SEIR case).** Normalize the constant population size to one. Let $S$, $E$, $I$, and $R$ be the nonnegative susceptible, exposed, infectious, and recovered fractions, with $S+E+I+R=1$. Let $\mu>0$ be the common birth and death rate, $\delta\ge 0$ the recovery rate, and $\theta>0$ the rate of progression from exposed to infectious.

Write the incidence as $f(S,I)=h(S)g(I)$ on $[0,1]^2$, taking both factors $h,g:[0,1]\to[0,\infty)$ to be nonnegative. Assume that $f$ is continuous on $[0,1]^2$ and that $\partial f/\partial S$, $\partial f/\partial I$, and $\partial^2 f/\partial I^2$ exist and are continuous on $(0,1]^2$, using one-sided derivatives at the upper endpoints. Assume $f(S,0)=f(0,I)=0$ for $S,I\in[0,1]$ and

$$
\frac{\partial f}{\partial S}>0,\qquad \frac{\partial f}{\partial I}>0,\qquad \frac{\partial^2 f}{\partial I^2}\le 0
$$

on $(0,1]^2$. Assume also that the right derivative $g'(0^+)$ exists and is finite.

The SEIR dynamics, with $R=1-S-E-I$, are

$$
\dot S=\mu-h(S)g(I)-\mu S,\qquad \dot E=h(S)g(I)-(\theta+\mu)E,\qquad \dot I=\theta E-(\delta+\mu)I.
$$

The basic reproduction number at the infection-free state $(S,E,I)=(1,0,0)$ is $R_0=\theta h(1)g'(0^+)/((\theta+\mu)(\delta+\mu))$. An endemic equilibrium is a steady state in the population simplex with $S>0$, $E>0$, and $I>0$.

If $R_0>1$, there is a unique endemic equilibrium, and it is globally asymptotically stable relative to the feasible states with all three reduced coordinates $S$, $E$, and $I$ strictly positive.

For a formulation with adapted incidence hypotheses, see [SEIR endemic global stability](../../../sir-seir-and-sis-models/global-stability-with-nonlinear-incidence/seir-endemic-globally-stable.md).

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md)

## Proof depends on

- [Equilibrium threshold for SEIRS with concave incidence](seirs-equilibrium-threshold-with-concave-incidence.md)

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, pp. 114–115, conditions (2.1)–(2.3) and boundary-slope discussion; Eq. (3.7) and Lemma 3.8, p. 120; Eq. (4.2), p. 122; Theorem 4.1(i) and its SEIR proof, pp. 123–124. <https://doi.org/10.1093/imammb/dqi001>
