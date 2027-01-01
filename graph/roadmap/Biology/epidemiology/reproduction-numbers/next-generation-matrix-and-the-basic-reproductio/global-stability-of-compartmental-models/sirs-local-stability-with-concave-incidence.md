# Local stability for SIRS with concave incidence

Consider the [SIRS model with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md). Let $N$ be the constant population, $f(S,I,N)$ the incidence, and $\mu$, $\delta$ and $\alpha$ the birth and death, recovery and loss-of-immunity rates. Assume the general-incidence hypotheses of that model, $N>0$ and nonnegative rates with $\alpha+\mu>0$ and $\delta+\mu>0$. Let

$$
R_0=\frac{f_I(N,0,N)}{\delta+\mu},
$$

where $f_I$ denotes the partial derivative with respect to $I$. Write $Q_0=(N,0)$ for the disease-free equilibrium, and, when $R_0>1$, fix the unique positive endemic equilibrium $Q^*=(S^*,I^*)$ given by the [equilibrium threshold for SIRS with concave incidence](sirs-equilibrium-threshold-with-concave-incidence.md).

Then:

1. If $R_0>1$, $Q^*$ is asymptotically stable.
2. If $R_0\le1$, there is no positive endemic equilibrium and $Q_0$ is asymptotically stable.

The rate conditions are needed: for $N=\delta=1$, $\alpha=\mu=0$ and $f=2SI$ one has $R_0=2$, but every equilibrium has $I=0$, and every $(S,0)$ is one.

## Depends on

- [Basic reproduction number for SIRS with concave incidence](sirs-basic-reproduction-number-with-concave-incidence.md).
- [Equilibrium threshold for SIRS with concave incidence](sirs-equilibrium-threshold-with-concave-incidence.md).

## Proof depends on

- [Incidence slope at a SIRS endemic equilibrium](sirs-endemic-incidence-slope-bound.md), Lemma 3.1.
- [Equilibrium threshold for SIRS with concave incidence](sirs-equilibrium-threshold-with-concave-incidence.md), Lemma 3.3.
- Theorem 3.4(i), p. 118: the displayed Jacobian determinant and trace inequalities at $Q^*$, using condition (2.2) and Lemma 3.1.
- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md), for the passage in Theorem 3.4(i), p. 118, from those inequalities to negative real parts of the eigenvalues.
- [Lyapunov's indirect method on ℝ × ℝ](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable-of-has-f.md), for the passage from a Hurwitz Jacobian to asymptotic stability.
- Theorem 3.4(ii), p. 118: the disease-free eigenvalues and the stable-node conclusion for $R_0<1$.
- [Jacobian determinant and trace at a SIRS endemic equilibrium](sirs-endemic-jacobian-determinant-and-trace.md).

## Expansion

- Resolve the parameter conventions named in the model definition, including those used in the strict Jacobian and eigenvalue inequalities.
- Complete the proof obligations inherited from Lemmas 3.1 and 3.3.
- Account for the source's asymptotic-stability claim at $R_0=1$. Its displayed disease-free eigenvalue $(R_0-1)(\delta+\mu)$ is zero there; the strict-threshold linearization argument does not settle this case. Preserve the stated $R_0\le1$ threshold.

## Sources

- A. Korobeinikov and P. K. Maini, *Non-linear incidence and stability of infectious disease models*, Mathematical Medicine and Biology **22** (2005), 113–128. Section 3.1, p. 118, Theorem 3.4 and its proof; p. 117, Eq. (3.5) and Lemma 3.3; p. 116, Lemma 3.1. <https://doi.org/10.1093/imammb/dqi001>
