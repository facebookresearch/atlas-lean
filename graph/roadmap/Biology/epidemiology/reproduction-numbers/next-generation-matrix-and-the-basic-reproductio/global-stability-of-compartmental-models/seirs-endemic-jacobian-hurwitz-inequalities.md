# Hurwitz inequalities for the SEIRS endemic Jacobian

**Lemma (Korobeinikov and Maini, Theorem 3.9(i), proof, pp. 120–121).** Let $Q^*=(S^*,E^*,I^*)$ be a positive endemic equilibrium of the [SEIRS system with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md) under its general-incidence hypotheses. Let $\mu$ be the common birth and death rate, $\delta$ the recovery rate, $\alpha$ the rate of loss of immunity, and $\theta$ the rate of progression from exposed to infectious. Set $A=\alpha+\mu$, $B=\theta+\mu$, and $C=\delta+\mu$. With the population size $N$ fixed, write $s=f_S(S^*,I^*,N)$ and $q=BC-\theta f_I(S^*,I^*,N)$, where the subscripts denote partial derivatives of the incidence function.

The Jacobian at $Q^*$ has monic characteristic polynomial $\lambda^3+a_1\lambda^2+a_2\lambda+a_3$, with

$$
\begin{aligned}
a_1 &= A+B+C+s,\\
a_2 &= A(B+C)+(B+C+\alpha)s+q,\\
a_3 &= \bigl(BC+\alpha(C+\theta)\bigr)s+Aq.
\end{aligned}
$$

These coefficients satisfy $a_1,a_2,a_3>0$ and $a_1a_2-a_3>0$.

## Proof

The displayed coefficients are those obtained from the Jacobian of Eq. (3.6) in the proof of Theorem 3.9(i). Condition (2.2) gives $s>0$, and Lemma 3.7 gives $q\ge 0$. Thus the coefficients are positive even when the slope bound is attained. In the same notation, the lower bound on p. 121 is

$$
a_1a_2-a_3\ge A(B+C)a_1+(B+C+\alpha)s^2+\bigl(B(B+C+\alpha)+A^2+C(\alpha+C)\bigr)s>0.
$$

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md), for the model.
- [Incidence slope at a SEIRS endemic equilibrium](seirs-endemic-incidence-slope-bound.md), Lemma 3.7.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, p. 114, condition (2.2); Section 3.2, p. 119, Eq. (3.6), and pp. 120–121, Lemma 3.7 and proof of Theorem 3.9(i). <https://doi.org/10.1093/imammb/dqi001>
