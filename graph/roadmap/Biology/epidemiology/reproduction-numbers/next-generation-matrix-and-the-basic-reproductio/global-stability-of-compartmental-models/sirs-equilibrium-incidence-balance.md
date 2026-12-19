# Incidence balance at a SIRS equilibrium

**Lemma (Korobeinikov and Maini, Section 3.1, p. 116, Eq. (3.2)).** In the reduced SIRS model, let $N$ be the constant total population, $S$ the susceptible population, $I$ the infectious population, and $f(S,I,N)$ the incidence rate. Let $\delta$ be the recovery rate and $\mu$ the common birth and death rate. The infectious-compartment equation is

$$
\dot I=f(S,I,N)-(\delta+\mu)I,
$$

where $\dot I$ is the time derivative of $I$. At any equilibrium $(S_e,I_e)$, where $\dot I=0$,

$$
f(S_e,I_e,N)=(\delta+\mu)I_e.
$$

**Proof.** Evaluate the infectious-compartment equation at $(S_e,I_e)$. Setting its left-hand side to zero and rearranging gives the identity.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md), for the reduced model and its parameter conventions.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.1, p. 116, Eqs. (3.1)–(3.2). <https://doi.org/10.1093/imammb/dqi001>
