# Equilibria of the NSFD scheme for the SAIR model

This page concerns the deterministic nonstandard (Mickens-type) finite-difference scheme for a SAIR epidemic model with saturated incidence. It asks how the fixed points of the scheme compare with the equilibria of the continuous model that the scheme discretizes.

Let $S, A, I, R \ge 0$ be the susceptible, asymptomatic, symptomatic infected and recovered (or quarantined) fractions of a population with equal birth and death rate $\mu > 0$, and consider the continuous model

$$\begin{aligned}
S' &= \mu - \frac{\beta_0 S I}{1 + \alpha I^2} - \mu S, &
A' &= \frac{\beta_0 S I}{1 + \alpha I^2} - (\sigma + \delta + \epsilon + \mu)A,\\
I' &= \sigma A - (r + d + \mu)I, &
R' &= rI + \epsilon A - \mu R,
\end{aligned}$$

with positive parameters: transmission rate $\beta_0$, saturation constant $\alpha$, progression rate $\sigma$, disease mortality $\delta$ and $d$ of asymptomatic and symptomatic individuals, asymptomatic recovery rate $\epsilon$, and treatment or quarantine rate $r$. An equilibrium of the continuous model is a constant solution, that is a point $(S, A, I, R)$ at which all four right-hand sides vanish. The disease-free equilibrium is $(1, 0, 0, 0)$, and an endemic equilibrium is an equilibrium with $I > 0$.

With step $\tau > 0$ and denominator function $h = 1 - e^{-\tau}$, the nonstandard (Mickens-type) explicit scheme, in its deterministic form, is

$$\begin{aligned}
S^{n+1} &= \frac{S^n + h\mu}{1 + h\mu + \dfrac{h\beta_0 I^n}{1 + \alpha (I^n)^2}}, &
A^{n+1} &= \frac{A^n + \dfrac{h\beta_0 S^n I^n}{1 + \alpha (I^n)^2}}{1 + h(\sigma + \delta + \epsilon + \mu)},\\
I^{n+1} &= \frac{I^n + h\sigma A^n}{1 + h(r + d + \mu)}, &
R^{n+1} &= \frac{R^n + h r I^n + h\epsilon A^n}{1 + h\mu},
\end{aligned}$$

for $n = 0, 1, 2, \dots$, where the iterate $(S^n, A^n, I^n, R^n)$ approximates $(S, A, I, R)$ at time $n\tau$. An equilibrium of the scheme is a fixed point of this map, that is a point with $(S^{n+1}, A^{n+1}, I^{n+1}, R^{n+1}) = (S^n, A^n, I^n, R^n)$.

The source's scheme (2.10) and map (3.6) print the $A$-denominator as $1 + h(\sigma + \delta\epsilon + \mu)$; this page writes $1 + h(\sigma + \delta + \epsilon + \mu)$, the loss rate of the continuous $A$-equation, because only with it does the fixed-point equation of the $A$-update, $(\sigma + \delta + \epsilon + \mu)A = \beta_0 SI/(1 + \alpha I^2)$, reproduce the model's equilibria as the theorem below and the source's own equilibrium analysis require.

**Theorem.** The scheme has exactly the same disease-free and endemic equilibria as the continuous model.

## Depends on

None.

## Proof depends on

None.

## Expansion

At a fixed point, $(S^{n+1}, A^{n+1}, I^{n+1}, R^{n+1}) = (S^n, A^n, I^n, R^n)$ turns each update into the corresponding steady-state equation of the ODE, so the equilibria coincide.

## Sources

- J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, "Analysis of a nonstandard computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like diseases", *Computer Methods and Programs in Biomedicine* (2021), Section 3, Theorem 4. <https://doi.org/10.1016/j.cmpb.2021.106054> (PMC8714259)
