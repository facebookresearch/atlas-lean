# Linear stability of the super-spreader model DFE

This page is about the linearization, in the infected variables, of the COVID-19 compartmental model with super-spreaders and hospital transmission at its disease-free equilibrium (DFE). It asks how the stability of this linearization depends on the basic reproduction number of the model.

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

with positive rates, $\rho_1, \rho_2 \ge 0$, $\rho_1 + \rho_2 \le 1$, and relative hospital infectiousness $l \ge 0$. Here $\beta$ is the transmission coefficient of symptomatic individuals and $\beta'$ is the higher transmission coefficient of super-spreaders. $\kappa$ is the rate at which individuals leave $E$. $\rho_1$ and $\rho_2$ are the proportions of exposed individuals who become symptomatic and super-spreaders. $\gamma_a$ is the hospitalization rate, $\gamma_i$ is the recovery rate without hospitalization and $\gamma_r$ is the recovery rate in hospital. $\delta_i$, $\delta_p$, $\delta_h$ are the disease-induced death rates in $I$, $P$, $H$. Write $\varpi_i = \gamma_a + \gamma_i + \delta_i$, $\varpi_p = \gamma_a + \gamma_i + \delta_p$, $\varpi_h = \gamma_r + \delta_h$.

The disease-free equilibrium is $(S, E, I, P, A, H, R, F) = (N, 0, \dots, 0)$. The basic reproduction number of the model is

$$R_0 = \frac{\beta\rho_1\,(\gamma_a l + \varpi_h)}{\varpi_i\,\varpi_h} + \frac{(\beta\gamma_a l + \beta'\varpi_h)\,\rho_2}{\varpi_p\,\varpi_h} .$$

Let $J_M$ be the Jacobian matrix, at the disease-free equilibrium, of the right-hand sides of the equations for $E$, $I$, $P$, $H$ with respect to $x = (E, I, P, H)$:

$$
J_M = \begin{pmatrix} -\kappa & \beta & \beta' & l\beta \\ \kappa\rho_1 & -\varpi_i & 0 & 0 \\ \kappa\rho_2 & 0 & -\varpi_p & 0 \\ 0 & \gamma_a & \gamma_a & -\varpi_h \end{pmatrix}.
$$

**Theorem.** The linear system $x' = J_M x$, the linearization of the equations for $E$, $I$, $P$, $H$ at the disease-free equilibrium, is locally asymptotically stable if $R_0 < 1$ and unstable if $R_0 > 1$: if $R_0 < 1$, every eigenvalue of $J_M$ has negative real part, and if $R_0 > 1$, $J_M$ has a positive real eigenvalue.

## Depends on

- [R0 of the super-spreader COVID-19 model](r0-of-the-super-spreader-covid-19-model.md)

## Proof depends on

- [Decoupling of A, R, F in the super-spreader model](decoupling-of-a-r-f-in-the-super-spreader-model.md)
- [R0 of the super-spreader COVID-19 model](r0-of-the-super-spreader-covid-19-model.md)

## Expansion

The theorem follows from the Liénard–Chipart conditions on the characteristic polynomial of the Jacobian in $(E, I, P, H)$, whose coefficients the authors rewrite in terms of $1 - R_0$. The source states the result as local asymptotic stability of $(N, 0, \dots, 0)$ for the whole system. That equilibrium is not isolated, because $(N - \varepsilon, 0, 0, 0, \varepsilon, 0, 0, 0)$ is an equilibrium for every $0 < \varepsilon < N$, so the result is stated here for the linearization in the infected variables.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Section 3.2, Theorem 1, <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).
