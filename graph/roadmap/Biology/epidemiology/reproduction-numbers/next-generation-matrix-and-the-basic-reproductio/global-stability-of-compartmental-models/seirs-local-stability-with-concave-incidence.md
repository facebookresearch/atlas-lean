# Local stability for SEIRS with concave incidence

Consider the [SEIRS model with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md), with constant population $N$ and incidence $f(S,I,N)$ independent of the exposed population $E$. Let $\mu$, $\delta$ and $\alpha$ be the birth and death, recovery and loss-of-immunity rates, and let $\theta$ be the coefficient of $E$ in the equation for $\dot I$. Assume the general-incidence hypotheses of that model, $N>0$ and nonnegative rates with $\theta>0$, $\alpha+\mu>0$ and $\delta+\mu>0$. Let

$$
R_0=\frac{\theta f_I(N,0,N)}{(\theta+\mu)(\delta+\mu)},
$$

where $f_I$ denotes the partial derivative with respect to $I$. Write $Q_0=(N,0,0)$ for the disease-free equilibrium, and, when $R_0>1$, fix the unique positive endemic equilibrium $Q^*=(S^*,E^*,I^*)$ given by the [equilibrium threshold for SEIRS with concave incidence](seirs-equilibrium-threshold-with-concave-incidence.md).

Then:

1. If $R_0>1$, $Q^*$ is asymptotically stable.
2. If $R_0\le1$, there is no positive endemic equilibrium and $Q_0$ is asymptotically stable.

## Depends on

- [Basic reproduction number for SEIRS with concave incidence](seirs-basic-reproduction-number-with-concave-incidence.md).
- [Equilibrium threshold for SEIRS with concave incidence](seirs-equilibrium-threshold-with-concave-incidence.md).

## Proof depends on

- [Incidence slope at a SEIRS endemic equilibrium](seirs-endemic-incidence-slope-bound.md), Lemma 3.7.
- [Equilibrium threshold for SEIRS with concave incidence](seirs-equilibrium-threshold-with-concave-incidence.md), Lemma 3.8.
- [Routh–Hurwitz criterion for cubic polynomials](../../../../../Analysis/control-theory/transfer-functions-and-feedback/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md).
- Theorem 3.9(i), p. 121: the characteristic polynomial of the endemic Jacobian and the model-specific coefficient inequalities obtained from Lemma 3.7 and condition (2.2).
- [Lyapunov's indirect method with existence of solutions](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md), for the passage in Theorem 3.9(i), p. 121, from a Hurwitz Jacobian to asymptotic stability.
- Theorem 3.9(ii), Section 3.2: the disease-free asymptotic-stability assertion.
- [Hurwitz inequalities for the SEIRS endemic Jacobian](seirs-endemic-jacobian-hurwitz-inequalities.md)
- [Characteristic polynomial at the SEIRS disease-free equilibrium](seirs-disease-free-jacobian-characteristic-polynomial.md)

## Expansion


The linked lemmas give the endemic characteristic coefficients and their Hurwitz inequalities, as well as the disease-free characteristic polynomial whose constant term vanishes at $R_0=1$. Resolve the parameter conventions in the SEIRS definition and complete the proof obligations inherited from Lemmas 3.7 and 3.8. At $R_0=1$, a nonlinear stability argument is still needed: the strict Routh–Hurwitz test does not settle asymptotic stability when the Jacobian has a zero eigenvalue.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.2, pp. 119–120, Eqs. (3.6)–(3.7), Lemmas 3.7–3.8 and Theorem 3.9; p. 121, the endemic proof of Theorem 3.9; Section 2, p. 114, condition (2.2). <https://doi.org/10.1093/imammb/dqi001>
