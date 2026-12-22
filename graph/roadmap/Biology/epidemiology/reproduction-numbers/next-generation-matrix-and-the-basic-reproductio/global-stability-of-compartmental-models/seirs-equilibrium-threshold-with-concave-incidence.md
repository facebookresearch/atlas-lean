# Equilibrium threshold for SEIRS with concave incidence

Consider the [SEIRS model with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md), with constant population $N$ and incidence $f(S,I,N)$ independent of the exposed population $E$. Let $\mu$, $\delta$ and $\alpha$ be the birth and death, recovery and loss-of-immunity rates, and let $\theta$ be the coefficient of $E$ in the equation for $\dot I$. Assume the general-incidence hypotheses of that model, and use

$$
R_0=\frac{\theta f_I(N,0,N)}{(\theta+\mu)(\delta+\mu)},
$$

where $f_I$ denotes the partial derivative with respect to $I$.

An equilibrium is a triple $(S,E,I)$ at which all three right-hand sides of the reduced SEIRS equations vanish. It is nonnegative if $S,E,I\ge0$, and a positive endemic equilibrium if $S,E,I>0$. Write $Q_0=(N,0,0)$ for the disease-free equilibrium.

Then:

1. If $R_0>1$, $Q_0$ is the unique disease-free equilibrium and there is exactly one positive endemic equilibrium $Q^*=(S^*,E^*,I^*)$.
2. If $R_0\le1$, there is no positive endemic equilibrium, and $Q_0$ is the only nonnegative equilibrium.

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md).

## Proof depends on

- [Equilibrium threshold for SIRS with concave incidence](sirs-equilibrium-threshold-with-concave-incidence.md), Lemma 3.3. Section 3.2, pp. 119–120, explicitly omits the proof of Lemma 3.8 because it is the same as the proof of Lemma 3.3.
- Section 3.2, pp. 119–120: the SEIRS equilibrium equalities preceding Lemma 3.7.

## Expansion

- Resolve the parameter conventions named in the SEIRS definition, including those for $\theta$ and $\alpha+\mu$ in the equilibrium equalities.
- Account for the adaptation of Lemma 3.3 to the SEIRS equilibrium equalities.
- Complete the proof obligations inherited from Lemma 3.3.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.2, pp. 119–120, Eqs. (3.6)–(3.7), the equilibrium equalities, Lemma 3.8 and the omitted-proof explanation; Section 3.1, p. 117, Lemma 3.3. <https://doi.org/10.1093/imammb/dqi001>
