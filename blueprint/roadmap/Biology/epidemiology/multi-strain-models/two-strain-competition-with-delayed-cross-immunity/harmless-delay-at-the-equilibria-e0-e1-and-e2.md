# Harmless delay at the equilibria E0, E1 and E2

This page concerns the cross-immunity delay in a two-strain epidemic model. It asks whether the length of the delay can change the stability of the disease-free equilibrium and of the two single-strain equilibria.

**Model.** Let $S$ be individuals susceptible to both strains, $I_1$ and $I_2$ those infectious with the established strain 1 and the emerging strain 2, and $R_l$ those recovered from strain 1, immune to it, and susceptible to strain 2 once a cross-immunity period $\tau \ge 0$ has elapsed. With positive parameters (recruitment $a$, natural death $d$, death rates $d_1, d_2$ of infected individuals, recovery rates $\gamma_1, \gamma_2$, transmission rates $\beta_1, \beta_2$),

$$\begin{aligned}
S' &= a - dS - \beta_1 S I_1 - \beta_2 S I_2,\\
I_1' &= \beta_1 S I_1 - (\gamma_1 + d_1) I_1,\\
I_2' &= \beta_2 S I_2 + \beta_2 R_l I_2 - (\gamma_2 + d_2) I_2,\\
R_l' &= \gamma_1 I_1(t - \tau) - \beta_2 R_l I_2 - d R_l .
\end{aligned}$$

Initial data are histories on the delay interval: $(S, I_1, I_2, R_l)(\theta) = \varphi(\theta)$ for $\theta \in [-\tau, 0]$, with $\varphi$ bounded, continuous and nonnegative.

**Equilibria.** For $i = 1, 2$, $R_i = a\beta_i/(d(d_i + \gamma_i))$ is the basic reproduction number of strain $i$. The disease-free and single-strain equilibria are

$$E_0 = \big(\tfrac ad, 0, 0, 0\big), \quad E_1 = \Big(\tfrac{\gamma_1 + d_1}{\beta_1}, \tfrac{d}{\beta_1}(R_1 - 1), 0, \tfrac{\gamma_1}{\beta_1}(R_1 - 1)\Big), \quad E_2 = \Big(\tfrac{\gamma_2 + d_2}{\beta_2}, 0, \tfrac{d}{\beta_2}(R_2 - 1), 0\Big).$$

The characteristic polynomials of an equilibrium are those whose roots are the eigenvalues of the system linearized at it, and they decide its local stability. A delay-induced stability switch is a change of the stability of an equilibrium as $\tau$ varies over $[0, \infty)$ with the other parameters fixed.

**Proposition.** For every $\tau \ge 0$, none of $E_0, E_1, E_2$ undergoes a delay-induced stability switch: $\tau$ does not enter the characteristic polynomials that decide their stability.

## Depends on

- [Existence of equilibria in the two-strain model](existence-of-equilibria-in-the-two-strain-model.md)

## Proof depends on

- [Local stability of the disease-free equilibrium](local-stability-of-the-disease-free-equilibrium.md)
- [Local stability of the strain-1 equilibrium](local-stability-of-the-strain-1-equilibrium.md)
- [Local stability of the strain-2 equilibrium](local-stability-of-the-strain-2-equilibrium.md)

## Expansion

At $E_0$ the Jacobian is block triangular, the delay term $\gamma_1 e^{-\lambda\tau}$ sitting off the diagonal. At $E_2$, $R_l^* = 0$, where $R_l^*$ is the $R_l$ coordinate of $E_2$, so the delayed term multiplies a zero perturbation coefficient and drops out.

## Sources

- B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang, "The emergence of a virus variant: dynamics of a competition model with cross-immunity time-delay validated by wastewater surveillance data for COVID-19", *Journal of Mathematical Biology* 86 (2023), 63, Proposition 9, <https://doi.org/10.1007/s00285-023-01900-0> (PMC10054223).
