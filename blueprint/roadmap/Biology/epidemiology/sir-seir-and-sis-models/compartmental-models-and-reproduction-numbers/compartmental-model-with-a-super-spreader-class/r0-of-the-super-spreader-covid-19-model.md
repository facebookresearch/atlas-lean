# R0 of the super-spreader COVID-19 model

This page computes the basic reproduction number of the COVID-19 compartmental model with super-spreaders and hospital transmission. It uses the next-generation matrix method, and it takes exposed, symptomatic, super-spreader and hospitalized individuals as the infected compartments.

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

with positive rates, $\rho_1, \rho_2 \ge 0$, $\rho_1 + \rho_2 \le 1$, and relative hospital infectiousness $l \ge 0$. Here $\beta$ is the transmission coefficient of symptomatic individuals and $\beta'$ is the higher transmission coefficient of super-spreaders. $\kappa$ is the rate at which individuals leave $E$. $\rho_1$ and $\rho_2$ are the proportions of exposed individuals who become symptomatic and super-spreaders. $\gamma_a$ is the hospitalization rate, $\gamma_i$ is the recovery rate without hospitalization and $\gamma_r$ is the recovery rate in hospital. $\delta_i$, $\delta_p$, $\delta_h$ are the disease-induced death rates in $I$, $P$, $H$. Asymptomatic individuals do not transmit in this model. Write $\varpi_i = \gamma_a + \gamma_i + \delta_i$, $\varpi_p = \gamma_a + \gamma_i + \delta_p$, $\varpi_h = \gamma_r + \delta_h$.

At the disease-free equilibrium $(S, E, I, P, A, H, R, F) = (N, 0, \dots, 0)$, let $J_F$ be the Jacobian, in $(E, I, P, H)$, of the rates at which new infections appear. Let $J_V$ be the Jacobian of the net rates out of these compartments:

$$
J_F = \begin{pmatrix} 0 & \beta & \beta' & l\beta \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad
J_V = \begin{pmatrix} \kappa & 0 & 0 & 0 \\ -\kappa\rho_1 & \varpi_i & 0 & 0 \\ -\kappa\rho_2 & 0 & \varpi_p & 0 \\ 0 & -\gamma_a & -\gamma_a & \varpi_h \end{pmatrix}.
$$

The next-generation matrix is $J_F J_V^{-1}$.

**Theorem.** With infected compartments $(E, I, P, H)$, the next-generation matrix at the disease-free equilibrium $(N, 0, \dots, 0)$ has spectral radius

$$R_0 = \frac{\beta\rho_1\,(\gamma_a l + \varpi_h)}{\varpi_i\,\varpi_h} + \frac{(\beta\gamma_a l + \beta'\varpi_h)\,\rho_2}{\varpi_p\,\varpi_h} .$$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

An exposed individual becomes symptomatic with probability $\rho_1$. It then infects at rate $\beta$ for mean time $1/\varpi_i$, and it is hospitalized with probability $\gamma_a/\varpi_i$. After that it infects at rate $l\beta$ for mean time $1/\varpi_h$, which gives $\beta(\varpi_h + \gamma_a l)/(\varpi_i\varpi_h)$. The super-spreader branch gives $(\beta'\varpi_h + \beta\gamma_a l)/(\varpi_p\varpi_h)$. Only $E$ receives new infections, so $J_F J_V^{-1}$ has rank one and its spectral radius is this expected sum. This agrees with the van den Driessche–Watmough computation in the source. With the parameter values fitted to Wuhan case data in the source, $R_0 = 0.945$.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Section 3.1, Eqs. (3)–(4), <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).
- P. van den Driessche, J. Watmough, "Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease transmission", Mathematical Biosciences 180 (2002) 29–48, <https://doi.org/10.1016/S0025-5564(02)00108-6>.
