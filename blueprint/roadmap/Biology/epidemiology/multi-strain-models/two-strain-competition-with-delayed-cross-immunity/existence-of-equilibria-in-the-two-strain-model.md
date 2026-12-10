# Existence of equilibria in the two-strain model

This page lists the equilibria of a two-strain epidemic model with a delayed cross-immunity period. It asks for which values of the strains' reproduction numbers each equilibrium exists as a biologically meaningful state.

**Model.** Let $S$ be individuals susceptible to both strains, $I_1$ and $I_2$ those infectious with the established strain 1 and the emerging strain 2, and $R_l$ those recovered from strain 1, immune to it, and susceptible to strain 2 once a cross-immunity period $\tau \ge 0$ has elapsed. With positive parameters (recruitment $a$, natural death $d$, death rates $d_1, d_2$ of infected individuals, recovery rates $\gamma_1, \gamma_2$, transmission rates $\beta_1, \beta_2$),

$$\begin{aligned}
S' &= a - dS - \beta_1 S I_1 - \beta_2 S I_2,\\
I_1' &= \beta_1 S I_1 - (\gamma_1 + d_1) I_1,\\
I_2' &= \beta_2 S I_2 + \beta_2 R_l I_2 - (\gamma_2 + d_2) I_2,\\
R_l' &= \gamma_1 I_1(t - \tau) - \beta_2 R_l I_2 - d R_l .
\end{aligned}$$

**Reproduction numbers.** For $i = 1, 2$, $R_i = a\beta_i/(d(d_i + \gamma_i))$ is the basic reproduction number of strain $i$.

**Equilibria.** Points $(S, I_1, I_2, R_l)$ are written in this order. The disease-free equilibrium $E_0$, the strain-1 equilibrium $E_1$ (only strain 1 present) and the strain-2 equilibrium $E_2$ (only strain 2 present) are

$$E_0 = \big(\tfrac ad, 0, 0, 0\big), \quad E_1 = \Big(\tfrac{\gamma_1 + d_1}{\beta_1}, \tfrac{d}{\beta_1}(R_1 - 1), 0, \tfrac{\gamma_1}{\beta_1}(R_1 - 1)\Big), \quad E_2 = \Big(\tfrac{\gamma_2 + d_2}{\beta_2}, 0, \tfrac{d}{\beta_2}(R_2 - 1), 0\Big),$$

and for $i = 1, 2$, $E_i$ denotes $E_1$ or $E_2$ respectively. The coexistence equilibrium $E_c$ is the equilibrium at which both strains are present, $I_1 > 0$ and $I_2 > 0$, with $S = (\gamma_1 + d_1)/\beta_1$.

**Existence.** $E_0$ exists when it is an equilibrium with nonnegative coordinates. The strain-$i$ equilibrium $E_i$ exists when its coordinates are nonnegative and its $I_i$ coordinate is positive, so that strain $i$ is present and $E_i$ differs from $E_0$. At $R_i = 1$ the displayed point $E_i$ coincides with $E_0$, so it is not counted as a strain-$i$ equilibrium. $E_c$ exists when it is an equilibrium with all four coordinates positive.

**Proposition.** The equilibria of the system are $E_0$, $E_1$, $E_2$ and $E_c$. $E_0$ always exists, $E_i$ exists iff $R_i > 1$, and $E_c$ exists iff
$$f(R_1) < R_2 < R_1 \quad\text{and}\quad R_2 < \frac{a\beta_1}{dd_1}, \qquad f(R_1) = \frac{a\beta_1}{d(\gamma_1 R_1 + d_1)} .$$

## Depends on

- [Reproduction numbers of the two strains](reproduction-numbers-of-the-two-strains.md)

## Proof depends on

None.

## Sources

- B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang, "The emergence of a virus variant: dynamics of a competition model with cross-immunity time-delay validated by wastewater surveillance data for COVID-19", *Journal of Mathematical Biology* 86 (2023), 63, Section 2, Equations (3)–(6) and Proposition 3, <https://doi.org/10.1007/s00285-023-01900-0> (PMC10054223).
