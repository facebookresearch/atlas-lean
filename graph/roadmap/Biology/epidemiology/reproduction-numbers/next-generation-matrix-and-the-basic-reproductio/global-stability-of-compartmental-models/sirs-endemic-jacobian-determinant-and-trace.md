# Jacobian determinant and trace at a SIRS endemic equilibrium

**Lemma (Korobeinikov and Maini, proof of Theorem 3.4(i), pp. 118–119).** Let $N$ be the constant population, $S$ the susceptible population, and $I$ the infectious population. Let $\mu$, $\delta$, and $\alpha$ be the nonnegative birth and death, recovery, and loss-of-immunity rates, respectively, with $\alpha+\mu>0$ as in Theorem 3.4(ii). Consider the SIRS equations from Eq. (3.1), p. 116:

$$
\begin{aligned}
\dot S&=(\alpha+\mu)N-f(S,I,N)-\alpha I-(\alpha+\mu)S,\\
\dot I&=f(S,I,N)-(\delta+\mu)I.
\end{aligned}
$$

Assume that the incidence $f$ is continuous together with its derivatives and satisfies conditions (2.1)–(2.3), p. 114: $f(S,0,N)=f(0,I,N)=0$, and $f_S>0$, $f_I>0$, and $f_{II}\le 0$ when $S,I>0$, where subscripts denote partial derivatives. At a positive endemic equilibrium $Q^*=(S^*,I^*)$, let $a=f_S(S^*,I^*,N)$ and $b=f_I(S^*,I^*,N)$. The Jacobian $J$ of the two equations at $Q^*$ satisfies

$$
\det J=(\alpha+\mu)(\delta+\mu-b)+(\alpha+\delta+\mu)a
\ge (\alpha+\delta+\mu)a>0
$$

and

$$
\operatorname{tr}J=b-a-\alpha-\delta-2\mu
\le -(a+\alpha+\mu)<0.
$$

In the proof of Theorem 3.4(i), the non-strict bounds use $b\le\delta+\mu$ from Lemma 3.1, while condition (2.2) gives $a>0$ for the strict signs.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md), for the model and incidence assumptions.

## Proof depends on

- [Incidence slope at a SIRS endemic equilibrium](sirs-endemic-incidence-slope-bound.md), Lemma 3.1.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 2, p. 114, conditions (2.1)–(2.3); Section 3.1, p. 116, Eq. (3.1), pp. 116–117, Lemma 3.1, and pp. 118–119, proof of Theorem 3.4(i), with the strict rate-sum sign in part (ii), p. 119. <https://doi.org/10.1093/imammb/dqi001>
