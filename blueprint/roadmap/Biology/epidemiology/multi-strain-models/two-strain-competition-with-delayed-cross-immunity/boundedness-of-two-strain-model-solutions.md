# Boundedness of two-strain model solutions

This page concerns a two-strain epidemic model in which recovery from the established strain gives immunity to the emerging strain for a fixed delay. It asks whether solutions that start from nonnegative histories stay bounded, so that they exist for all positive time.

**Model.** Let $S$ be individuals susceptible to both strains, $I_1$ and $I_2$ those infectious with the established strain 1 and the emerging strain 2, and $R_l$ those recovered from strain 1, immune to it, and susceptible to strain 2 once a cross-immunity period $\tau \ge 0$ has elapsed. With positive parameters (recruitment $a$, natural death $d$, death rates $d_1, d_2$ of infected individuals, recovery rates $\gamma_1, \gamma_2$, transmission rates $\beta_1, \beta_2$),

$$\begin{aligned}
S' &= a - dS - \beta_1 S I_1 - \beta_2 S I_2,\\
I_1' &= \beta_1 S I_1 - (\gamma_1 + d_1) I_1,\\
I_2' &= \beta_2 S I_2 + \beta_2 R_l I_2 - (\gamma_2 + d_2) I_2,\\
R_l' &= \gamma_1 I_1(t - \tau) - \beta_2 R_l I_2 - d R_l .
\end{aligned}$$

Initial data are histories on the delay interval: $(S, I_1, I_2, R_l)(\theta) = \varphi(\theta)$ for $\theta \in [-\tau, 0]$, with $\varphi$ bounded, continuous and nonnegative.

**Proposition.** Such histories give bounded solutions on $[0, \infty)$.

## Depends on

None.

## Proof depends on

- [Nonnegativity of two-strain model solutions](nonnegativity-of-two-strain-model-solutions.md)

## Sources

- B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang, "The emergence of a virus variant: dynamics of a competition model with cross-immunity time-delay validated by wastewater surveillance data for COVID-19", *Journal of Mathematical Biology* 86 (2023), 63, Proposition 2, <https://doi.org/10.1007/s00285-023-01900-0> (PMC10054223).
