# An interior SIRS incidence slope equals the equilibrium chord slope

**Lemma (Korobeinikov and Maini, Section 3.1, p. 117, first mean-value step in the proof of Lemma 3.1).** Let $(S^*,I^*)$ be a positive equilibrium of a reduced SIRS model, with susceptible population $S^*>0$, infectious population $I^*>0$, constant total population $N$, and incidence rate $f(S,I,N)$. The infectious equation is $\dot I=f(S,I,N)-(\delta+\mu)I$, where $\dot I$ is the time derivative of $I$, $\delta$ is the recovery rate, and $\mu$ is the common birth and death rate. At the equilibrium, $\dot I=0$. Assume $f(S^*,0,N)=0$ and that $g(x)=f(S^*,x,N)$ is continuous on $[0,I^*]$ and differentiable on $(0,I^*)$. Then there exists $I_1\in(0,I^*)$ such that

$$
g'(I_1)=\frac{g(I^*)-g(0)}{I^*}=\delta+\mu.
$$

**Proof.** The hypothesis $f(S^*,0,N)=0$ gives $g(0)=0$, and the equilibrium incidence balance gives $g(I^*)=(\delta+\mu)I^*$. Apply the mean value theorem to $g$ on $[0,I^*]$ and substitute these endpoint values.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md), for the reduced model and its parameter conventions.

## Proof depends on

- [Incidence balance at a SIRS equilibrium](sirs-equilibrium-incidence-balance.md), for the incidence at $I^*$.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, p. 114, Eq. (2.1); Section 3.1, p. 116, Eqs. (3.1)–(3.2), and p. 117, the first mean-value application in the proof of Lemma 3.1. <https://doi.org/10.1093/imammb/dqi001>
