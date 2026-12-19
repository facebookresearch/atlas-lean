# SIR disease-free global stability with separable concave incidence

**Theorem (Korobeinikov and Maini, Theorem 4.1(ii), SIR case).** Normalize the constant population size to one. Let $S$, $I$, and $R$ be the nonnegative susceptible, infectious, and recovered fractions, with $S+I+R=1$. Let $\mu>0$ be the common birth and death rate and $\delta\ge 0$ the recovery rate.

Write the incidence as $f(S,I)=h(S)g(I)$ on $[0,1]^2$, taking both factors $h,g:[0,1]\to[0,\infty)$ to be nonnegative. Assume that $f$ is continuous on $[0,1]^2$ and that $\partial f/\partial S$, $\partial f/\partial I$, and $\partial^2 f/\partial I^2$ exist and are continuous on $(0,1]^2$, using one-sided derivatives at the upper endpoints. Assume $f(S,0)=f(0,I)=0$ for $S,I\in[0,1]$ and

$$
\frac{\partial f}{\partial S}>0,\qquad \frac{\partial f}{\partial I}>0,\qquad \frac{\partial^2 f}{\partial I^2}\le 0
$$

on $(0,1]^2$. Assume also that the right derivative $g'(0^+)$ exists and is finite.

The SIR dynamics, with $R=1-S-I$, are

$$
\dot S=\mu-h(S)g(I)-\mu S,\qquad \dot I=h(S)g(I)-(\delta+\mu)I.
$$

The infection-free equilibrium is $Q_0=(1,0,0)$ in the coordinates $(S,I,R)$, and its basic reproduction number is $R_0=h(1)g'(0^+)/(\delta+\mu)$. An endemic equilibrium is a steady state in the population simplex with $S>0$ and $I>0$.

If $R_0\le 1$, no endemic equilibrium exists, and $Q_0$ is globally asymptotically stable on the population simplex.

For a formulation with adapted incidence hypotheses, see [SIR disease-free global stability](../../../sir-seir-and-sis-models/global-stability-with-nonlinear-incidence/sir-disease-free-globally-stable.md).

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md)

## Proof depends on

- [Equilibrium threshold for SIRS with concave incidence](sirs-equilibrium-threshold-with-concave-incidence.md)

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, pp. 114–115, conditions (2.1)–(2.3) and boundary-slope discussion; Eq. (3.5) and Lemma 3.3, pp. 117–118; Eq. (4.1), p. 122; Theorem 4.1(ii), p. 123, and its proof, pp. 125–126, with the SIR case noted on p. 126. <https://doi.org/10.1093/imammb/dqi001>
