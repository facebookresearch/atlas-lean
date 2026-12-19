# An interior point attains the SEIRS endemic incidence secant slope

**Lemma (Korobeinikov and Maini, §3.2, pp. 119–120, first mean value step in the reduction of Lemma 3.7 to Lemma 3.1).** Consider the [SEIRS model with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md). Let $N$ be the constant total population, let $S$, $E$, and $I$ be the susceptible, exposed, and infectious populations, and let $f(S,I,N)$ be the incidence rate. Write $\mu$ for the common birth and death rate, $\delta$ for the recovery rate, and $\theta\ne 0$ for the progression rate from exposed to infectious. The exposed and infectious equations are

$$
\dot E=f(S,I,N)-(\theta+\mu)E,\qquad \dot I=\theta E-(\delta+\mu)I,
$$

where $\dot E$ and $\dot I$ denote the time derivatives of $E$ and $I$, respectively. Let $(S^*,E^*,I^*)$ be an endemic equilibrium with $S^*,E^*,I^*>0$, so both displayed time derivatives vanish there. Assume $f(S^*,0,N)=0$ and that $x\mapsto f(S^*,x,N)$ is continuous on $[0,I^*]$ and differentiable on $(0,I^*)$. Then there is a $c\in(0,I^*)$ such that the partial derivative with respect to the infectious population satisfies

$$
f_I(S^*,c,N)=\frac{\theta+\mu}{\theta}(\delta+\mu).
$$

## Proof

The exposed and infectious equations at equilibrium give $f(S^*,I^*,N)=(\theta+\mu)E^*$ and $\theta E^*=(\delta+\mu)I^*$. Since $\theta\ne 0$, solve the second equation for $E^*$ and substitute into the first to obtain

$$
f(S^*,I^*,N)=\frac{\theta+\mu}{\theta}(\delta+\mu)I^*.
$$

Fix $S^*$ and $N$ and define $g(x)=f(S^*,x,N)$. By hypothesis, $g(0)=0$, $g$ is continuous on $[0,I^*]$ and differentiable on $(0,I^*)$, and $I^*>0$. The mean value theorem therefore gives a $c\in(0,I^*)$ with

$$
f_I(S^*,c,N)=g'(c)=\frac{g(I^*)-g(0)}{I^*}=\frac{\theta+\mu}{\theta}(\delta+\mu).
$$

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md).

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.2, pp. 119–120, Eq. (3.6), the equilibrium identities and condition (2.1) immediately before Lemma 3.7, and the omitted-proof note after Lemma 3.8; Section 3.1, pp. 116–117, the first mean value step in the proof of Lemma 3.1. <https://doi.org/10.1093/imammb/dqi001>
