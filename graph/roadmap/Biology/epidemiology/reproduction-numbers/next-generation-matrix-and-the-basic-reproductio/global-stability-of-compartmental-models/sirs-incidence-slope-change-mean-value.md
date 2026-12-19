# Mean-value identity for the change in the SIRS incidence slope

**Lemma (Korobeinikov and Maini, Section 3.1, p. 117, second mean-value step in the proof of Lemma 3.1).** Let $(S^*,I^*)$ be a positive equilibrium of the reduced SIRS model, with susceptible population $S^*$, infectious population $I^*$, constant total population $N$, and incidence rate $f(S,I,N)$. Write $f_I$ and $f_{II}$ for the first and second partial derivatives with respect to the infectious population $I$. Let $\delta$ be the recovery rate and $\mu$ the common birth and death rate. Suppose $I_1\in(0,I^*)$ satisfies $f_I(S^*,I_1,N)=\delta+\mu$ and that $x\mapsto f_I(S^*,x,N)$ is continuous on $[I_1,I^*]$ and differentiable on $(I_1,I^*)$. Then there exists $I_0\in(I_1,I^*)$ such that

$$
f_{II}(S^*,I_0,N)=\frac{f_I(S^*,I^*,N)-(\delta+\mu)}{I^*-I_1}.
$$

**Proof.** Apply the mean value theorem to $x\mapsto f_I(S^*,x,N)$ on $[I_1,I^*]$. Its derivative at the resulting point $I_0$ is $f_{II}(S^*,I_0,N)$. In the difference quotient, substitute $f_I(S^*,I_1,N)=\delta+\mu$.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md), for the SIRS model and its parameter conventions.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.1, p. 116, model and parameter conventions, and p. 117, the second mean-value application in the proof of Lemma 3.1. <https://doi.org/10.1093/imammb/dqi001>
