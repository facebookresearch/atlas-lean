# Positivity of the NSFD scheme for the SAIR model

This page concerns the deterministic nonstandard (Mickens-type) finite-difference scheme for a SAIR epidemic model with saturated incidence. It asks whether the iterates of the scheme exist, are unique and keep the sign of the population fractions, whatever the step size.

Let $S, A, I, R \ge 0$ be the susceptible, asymptomatic, symptomatic infected and recovered (or quarantined) fractions of a population with equal birth and death rate $\mu > 0$, and consider

$$\begin{aligned}
S' &= \mu - \frac{\beta_0 S I}{1 + \alpha I^2} - \mu S, &
A' &= \frac{\beta_0 S I}{1 + \alpha I^2} - (\sigma + \delta + \epsilon + \mu)A,\\
I' &= \sigma A - (r + d + \mu)I, &
R' &= rI + \epsilon A - \mu R,
\end{aligned}$$

with positive parameters: transmission rate $\beta_0$, saturation constant $\alpha$, progression rate $\sigma$, disease mortality $\delta$ and $d$ of asymptomatic and symptomatic individuals, asymptomatic recovery rate $\epsilon$, and treatment or quarantine rate $r$.

With step $\tau > 0$ and denominator function $h = 1 - e^{-\tau}$, the nonstandard (Mickens-type) explicit scheme, in its deterministic form, is

$$\begin{aligned}
S^{n+1} &= \frac{S^n + h\mu}{1 + h\mu + \dfrac{h\beta_0 I^n}{1 + \alpha (I^n)^2}}, &
A^{n+1} &= \frac{A^n + \dfrac{h\beta_0 S^n I^n}{1 + \alpha (I^n)^2}}{1 + h(\sigma + \delta + \epsilon + \mu)},\\
I^{n+1} &= \frac{I^n + h\sigma A^n}{1 + h(r + d + \mu)}, &
R^{n+1} &= \frac{R^n + h r I^n + h\epsilon A^n}{1 + h\mu},
\end{aligned}$$

for $n = 0, 1, 2, \dots$, where the iterate $(S^n, A^n, I^n, R^n)$ approximates $(S, A, I, R)$ at time $n\tau$ and starts from the initial data $(S, A, I, R)^0$. A solution of the scheme is such a sequence of iterates. The source's scheme (2.10) prints the $A$-denominator as $1 + h(\sigma + \delta\epsilon + \mu)$; this page writes $1 + h(\sigma + \delta + \epsilon + \mu)$, the loss rate of the continuous $A$-equation.

**Theorem.** For positive initial data the deterministic scheme has a unique solution, and all iterates are positive for every step size.

## Depends on

None.

## Proof depends on

None.

## Expansion

Each update is a ratio of sums of nonnegative terms, because loss terms are evaluated implicitly in the denominator and gain terms explicitly in the numerator, so positivity holds by induction regardless of $\tau$.

## Sources

- J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, "Analysis of a nonstandard computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like diseases", *Computer Methods and Programs in Biomedicine* (2021), Section 3, Theorem 2. <https://doi.org/10.1016/j.cmpb.2021.106054> (PMC8714259)
