# Incidence slope at a SIRS endemic equilibrium

Consider the [SIRS model with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md), with constant population $N$, incidence $f(S,I,N)$, birth and death rate $\mu$, recovery rate $\delta$ and loss-of-immunity rate $\alpha$. Assume the general-incidence hypotheses of that model.

Let $Q^*=(S^*,I^*)$ be a positive endemic equilibrium, so $S^*>0$ and $I^*>0$ and both right-hand sides of the reduced SIRS equations vanish there. Then

$$
f_I(S^*,I^*,N)\le\delta+\mu.
$$

Equality implies

$$
f_{II}(S^*,I,N)=0\qquad\text{for every }I\in(0,I^*).
$$

Here $f_I$ and $f_{II}$ denote the first and second partial derivatives with respect to $I$.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md), for the model, incidence hypotheses and parameter conventions.

## Proof depends on

- Section 3.1, p. 116, Eq. (3.2): the equilibrium incidence equality.
- Lemma 3.1, p. 116: two applications of the mean value theorem to the function $\tilde f(I)=f(S^*,I,N)$, together with conditions (2.1)–(2.3).
- [Incidence balance at a SIRS equilibrium](sirs-equilibrium-incidence-balance.md)
- [An interior SIRS incidence slope equals the equilibrium chord slope](sirs-incidence-interior-chord-slope.md)
- [Mean-value identity for the change in the SIRS incidence slope](sirs-incidence-slope-change-mean-value.md)

## Expansion


The model page supplies the parameter conventions, and the equilibrium balance and two mean-value steps establish the slope bound. In the equality case, the second mean-value identity identifies a point of zero curvature. It remains to justify why $f_{II}(S^*,I,N)=0$ for every $I\in(0,I^*)$.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.1, p. 116, Eq. (3.2) and Lemma 3.1; Section 2, p. 114, conditions (2.1)–(2.3). <https://doi.org/10.1093/imammb/dqi001>
