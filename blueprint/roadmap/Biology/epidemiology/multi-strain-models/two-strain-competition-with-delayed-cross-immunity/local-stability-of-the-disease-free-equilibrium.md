# Local stability of the disease-free equilibrium

This page concerns the disease-free equilibrium of a two-strain epidemic model with a delayed cross-immunity period. It asks for which reproduction numbers of the two strains this equilibrium is locally stable and for which it is unstable.

**Model.** Let $S$ be individuals susceptible to both strains, $I_1$ and $I_2$ those infectious with the established strain 1 and the emerging strain 2, and $R_l$ those recovered from strain 1, immune to it, and susceptible to strain 2 once a cross-immunity period $\tau \ge 0$ has elapsed. With positive parameters (recruitment $a$, natural death $d$, death rates $d_1, d_2$ of infected individuals, recovery rates $\gamma_1, \gamma_2$, transmission rates $\beta_1, \beta_2$),

$$\begin{aligned}
S' &= a - dS - \beta_1 S I_1 - \beta_2 S I_2,\\
I_1' &= \beta_1 S I_1 - (\gamma_1 + d_1) I_1,\\
I_2' &= \beta_2 S I_2 + \beta_2 R_l I_2 - (\gamma_2 + d_2) I_2,\\
R_l' &= \gamma_1 I_1(t - \tau) - \beta_2 R_l I_2 - d R_l .
\end{aligned}$$

**Reproduction numbers and equilibrium.** For $i = 1, 2$, $R_i = a\beta_i/(d(d_i + \gamma_i))$ is the basic reproduction number of strain $i$. The disease-free equilibrium is $E_0 = \big(\tfrac ad, 0, 0, 0\big)$.

**Proposition.** $E_0$ is locally asymptotically stable if $\max\{R_1, R_2\} < 1$ and unstable if $R_1 > 1$ or $R_2 > 1$.

## Depends on

- [Reproduction numbers of the two strains](reproduction-numbers-of-the-two-strains.md)
- [Existence of equilibria in the two-strain model](existence-of-equilibria-in-the-two-strain-model.md)

## Proof depends on

- [Eigenvalues of a block lower-triangular matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/mem-spectrum-from-blocks-zero.md)

## Expansion

At $E_0$ the Jacobian is block triangular with eigenvalues $-d$ (twice, the delay term $\gamma_1 e^{-\lambda\tau}$ sitting off the diagonal), $(d_1 + \gamma_1)(R_1 - 1)$ and $(d_2 + \gamma_2)(R_2 - 1)$.

## Sources

- B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang, "The emergence of a virus variant: dynamics of a competition model with cross-immunity time-delay validated by wastewater surveillance data for COVID-19", *Journal of Mathematical Biology* 86 (2023), 63, Proposition 4, <https://doi.org/10.1007/s00285-023-01900-0> (PMC10054223).
