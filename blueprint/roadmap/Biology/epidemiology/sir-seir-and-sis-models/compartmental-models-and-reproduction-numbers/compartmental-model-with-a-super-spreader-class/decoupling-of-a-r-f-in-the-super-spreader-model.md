# Decoupling of A, R, F in the super-spreader model

This page is about the structure of the COVID-19 compartmental model with super-spreaders and hospital transmission. It asks which of the eight equations can be solved once the others are known, so that the analysis of the model needs fewer state variables.

**Setting.** A closed population of size $N$ is split into susceptible $S$, exposed $E$, symptomatic infectious $I$, super-spreaders $P$, asymptomatic $A$, hospitalized $H$, recovered $R$ and dead $F$:

$$
\begin{aligned}
S' &= -\frac{S}{N}\bigl(\beta I + l\beta H + \beta' P\bigr), &
E' &= \frac{S}{N}\bigl(\beta I + l\beta H + \beta' P\bigr) - \kappa E,\\
I' &= \kappa\rho_1 E - (\gamma_a + \gamma_i + \delta_i) I, &
P' &= \kappa\rho_2 E - (\gamma_a + \gamma_i + \delta_p) P,\\
A' &= \kappa(1 - \rho_1 - \rho_2) E, &
H' &= \gamma_a (I + P) - (\gamma_r + \delta_h) H,\\
R' &= \gamma_i (I + P) + \gamma_r H, &
F' &= \delta_i I + \delta_p P + \delta_h H,
\end{aligned}
$$

with positive rates, $\rho_1, \rho_2 \ge 0$, $\rho_1 + \rho_2 \le 1$, and relative hospital infectiousness $l \ge 0$. Here $\beta$ is the transmission coefficient of symptomatic individuals and $\beta'$ is the higher transmission coefficient of super-spreaders. $\kappa$ is the rate at which individuals leave $E$. $\rho_1$ and $\rho_2$ are the proportions of exposed individuals who become symptomatic and super-spreaders. $\gamma_a$ is the hospitalization rate, $\gamma_i$ is the recovery rate without hospitalization and $\gamma_r$ is the recovery rate in hospital. $\delta_i$, $\delta_p$, $\delta_h$ are the disease-induced death rates in $I$, $P$, $H$.

**Lemma.** The equations for $A$, $R$ and $F$ decouple: $A$, $R$, $F$ are integrals of $E$, $I + P$, $H$, and $S = N - (E + I + P + A + H + R + F)$. Precisely, $A$, $R$ and $F$ do not appear on the right-hand sides of the equations for $S$, $E$, $I$, $P$ and $H$, and for a solution $(S, E, I, P, A, H, R, F)$ on $[0, \infty)$ with $A(0) = R(0) = F(0) = 0$ and $S(0) + E(0) + I(0) + P(0) + A(0) + H(0) + R(0) + F(0) = N$, for every $t \ge 0$

$$
\begin{aligned}
A(t) &= \kappa(1 - \rho_1 - \rho_2)\int_0^t E(s)\,ds,\\
R(t) &= \gamma_i\int_0^t \bigl(I(s) + P(s)\bigr)\,ds + \gamma_r\int_0^t H(s)\,ds,\\
F(t) &= \delta_i\int_0^t I(s)\,ds + \delta_p\int_0^t P(s)\,ds + \delta_h\int_0^t H(s)\,ds,
\end{aligned}
$$

and $S(t) = N - \bigl(E(t) + I(t) + P(t) + A(t) + H(t) + R(t) + F(t)\bigr)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The lemma is direct integration and conservation of $N$: the right-hand sides of the eight equations sum to zero.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Section 3.2, Eqs. (5)–(6), <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).
