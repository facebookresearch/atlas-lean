# Characteristic polynomial at the SEIRS disease-free equilibrium

**Lemma (Korobeinikov and Maini, Theorem 3.9(ii), proof, pp. 121–122).** In the [SEIRS system with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md), let $N$ be the constant population size and let $Q_0=(N,0,0)$ be the disease-free equilibrium in susceptible, exposed, and infectious coordinates. Let $\mu$ be the common birth and death rate, $\delta$ the recovery rate, $\alpha$ the rate of loss of immunity, and $\theta$ the rate of progression from exposed to infectious. Write $A=\alpha+\mu$, $B=\theta+\mu$, and $C=\delta+\mu$. Let $f_I$ denote the partial derivative of the incidence with respect to the infectious count. Assume that the rates are nonnegative and $BC>0$, and set $R_0=\theta f_I(N,0,N)/(BC)$.

The Jacobian at $Q_0$ has monic characteristic polynomial $\lambda^3+a_1\lambda^2+a_2\lambda+a_3$, where

$$
\begin{aligned}
a_1 &= A+B+C,\\
a_2 &= A(B+C)+BC(1-R_0),\\
a_3 &= ABC(1-R_0).
\end{aligned}
$$

The second Hurwitz determinant is $a_1a_2-a_3=(B+C)a_2+A^2(B+C)$.

In particular, at $R_0=1$ the constant term is zero, so the Jacobian has a zero eigenvalue. This calculation does not establish nonlinear asymptotic stability at equality.

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md), for the model and $R_0$.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.2, pp. 119–120, Eqs. (3.6)–(3.7), and pp. 121–122, proof of Theorem 3.9(ii). <https://doi.org/10.1093/imammb/dqi001>
