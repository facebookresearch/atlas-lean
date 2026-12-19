# SIRS equilibrium balance equations

**Lemma (Korobeinikov and Maini, Section 3.1, p. 116, Eqs. (3.1)–(3.3)).** Let $S$ and $I$ be the susceptible and infectious populations, $N$ the constant total population, and $f(S,I,N)$ the incidence rate. Write $\mu$ for the common birth and death rate, $\delta$ for the recovery rate, and $\alpha$ for the loss-of-immunity rate. The reduced SIRS equations are

$$
\begin{aligned}
\dot S &= (\alpha+\mu)N-f(S,I,N)-\alpha I-(\alpha+\mu)S,\\
\dot I &= f(S,I,N)-(\delta+\mu)I.
\end{aligned}
$$

A pair $(S,I)$ is an equilibrium if and only if

$$
f(S,I,N)=(\delta+\mu)I,\qquad (\alpha+\mu)S+(\alpha+\mu+\delta)I=(\alpha+\mu)N.
$$

When $\alpha+\mu>0$, the second equality is the line

$$
S=N-\frac{\alpha+\mu+\delta}{\alpha+\mu}I.
$$

If also $\delta\ge0$, its slope is $-(\alpha+\mu+\delta)/(\alpha+\mu)<0$.

**Proof.** In the displayed system, $\dot I=0$ is equivalent to the first balance equality. Under that equality, substituting $f(S,I,N)=(\delta+\mu)I$ into the displayed equation for $\dot S$ makes $\dot S=0$ equivalent to the second balance equality. Solving the second equality for $S$ gives the line and the stated slope.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md).

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.1, p. 116, Eqs. (3.1)–(3.3); p. 117, proof of Lemma 3.3, discussion of the line defined by Eq. (3.3). <https://doi.org/10.1093/imammb/dqi001>
