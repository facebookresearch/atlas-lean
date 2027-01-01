# Equilibrium threshold for SIRS with concave incidence

Consider the [SIRS model with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md). Let $N$ be the constant population, let $f(S,I,N)$ be the incidence, and let $\mu$, $\delta$ and $\alpha$ be the birth and death, recovery and loss-of-immunity rates. Assume the general-incidence hypotheses of that model, $N>0$ and nonnegative rates with $\alpha+\mu>0$ and $\delta+\mu>0$, and use the basic reproduction number

$$
R_0=\frac{f_I(N,0,N)}{\delta+\mu},
$$

where $f_I$ denotes the partial derivative with respect to $I$.

An equilibrium is a pair $(S,I)$ at which both right-hand sides of the reduced SIRS equations vanish. It is nonnegative if $S,I\ge0$, and a positive endemic equilibrium if $S,I>0$. Write $Q_0=(N,0)$ for the disease-free equilibrium.

Then:

1. If $R_0>1$, there is exactly one positive endemic equilibrium $Q^*=(S^*,I^*)$, in addition to $Q_0$.
2. If $R_0\le1$, $Q_0$ is the only nonnegative equilibrium.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md).

## Proof depends on

- Section 3.1, p. 116, Eqs. (3.2)–(3.3): the SIRS equilibrium equalities.
- The proof of Lemma 3.3, Section 3.1, p. 117: its intermediate steps require identification.
- [SIRS equilibrium balance equations](sirs-equilibrium-balance-equations.md)
- [Local monotonicity of the SIRS infection-balance curve](sirs-infection-balance-curve-monotonicity.md)
- [Monotonicity of the SIRS boundary incidence derivative](sirs-boundary-incidence-derivative-monotonicity.md)

## Expansion


The dependencies give the equilibrium balance line, the local monotonicity of the positive infection-balance curve, and the ordering of the boundary incidence derivative. Under the rate conditions of the statement, justify the domain and boundary behavior of the positive curve, and prove that it intersects the balance line at exactly one positive infectious population when $R_0>1$ and at none when $R_0\le 1$, including equality.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.1, p. 117, Eq. (3.5) and Lemma 3.3; p. 116, Eqs. (3.2)–(3.3); Section 2, p. 114, conditions (2.1)–(2.3). <https://doi.org/10.1093/imammb/dqi001>
