# Local stability of the strain-1 equilibrium

This page concerns the equilibrium of a two-strain epidemic model with delayed cross-immunity in which only the established strain 1 persists. It asks for which reproduction numbers this equilibrium is stable and for which the emerging strain can invade it.

**Model.** Let $S$ be individuals susceptible to both strains, $I_1$ and $I_2$ those infectious with the established strain 1 and the emerging strain 2, and $R_l$ those recovered from strain 1, immune to it, and susceptible to strain 2 once a cross-immunity period $\tau \ge 0$ has elapsed. With positive parameters (recruitment $a$, natural death $d$, death rates $d_1, d_2$ of infected individuals, recovery rates $\gamma_1, \gamma_2$, transmission rates $\beta_1, \beta_2$),

$$\begin{aligned}
S' &= a - dS - \beta_1 S I_1 - \beta_2 S I_2,\\
I_1' &= \beta_1 S I_1 - (\gamma_1 + d_1) I_1,\\
I_2' &= \beta_2 S I_2 + \beta_2 R_l I_2 - (\gamma_2 + d_2) I_2,\\
R_l' &= \gamma_1 I_1(t - \tau) - \beta_2 R_l I_2 - d R_l .
\end{aligned}$$

**Reproduction numbers and equilibrium.** For $i = 1, 2$, $R_i = a\beta_i/(d(d_i + \gamma_i))$ is the basic reproduction number of strain $i$. When $R_1 > 1$ the strain-1 equilibrium

$$E_1 = \Big(\tfrac{\gamma_1 + d_1}{\beta_1}, \tfrac{d}{\beta_1}(R_1 - 1), 0, \tfrac{\gamma_1}{\beta_1}(R_1 - 1)\Big)$$

exists. Let

$$f(R_1) = \frac{a\beta_1}{d(\gamma_1 R_1 + d_1)} .$$

**Proposition.** If $R_1 > 1$: $E_1$ is asymptotically stable if $R_2 < f(R_1)$ and unstable if $R_2 > f(R_1)$.

## Depends on

- [Reproduction numbers of the two strains](reproduction-numbers-of-the-two-strains.md)
- [Existence of equilibria in the two-strain model](existence-of-equilibria-in-the-two-strain-model.md)

## Proof depends on

- [Eigenvalues of a block lower-triangular matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/mem-spectrum-from-blocks-zero.md)

## Expansion

At $E_1$ the $I_2$ direction decouples, with growth rate $\beta_2(S^* + R_l^*) - (\gamma_2 + d_2)$, where $S^*$ and $R_l^*$ are the $S$ and $R_l$ coordinates of $E_1$ and $S^* + R_l^* = \frac{\gamma_1 + d_1}{\beta_1} + \frac{\gamma_1}{\beta_1}(R_1 - 1)$; this is negative exactly when $R_2 < f(R_1)$, and the remaining block is that of the one-strain model, stable for $R_1 > 1$. Since $a\beta_1/d = R_1(d_1 + \gamma_1)$, as a function of $R_1$ with $d_1, \gamma_1$ fixed, $f(R_1) = R_1(d_1 + \gamma_1)/(\gamma_1 R_1 + d_1)$. It satisfies $f(1) = 1$, is increasing, is bounded by its limit $(d_1 + \gamma_1)/\gamma_1$ as $R_1 \to \infty$ (not $0$), and $f(R_1) < R_1$ for $R_1 > 1$, with $R_1 - f(R_1) = \gamma_1 R_1(R_1 - 1)/(\gamma_1 R_1 + d_1)$. So the recovered pool $R_l^*$ that strain 1 builds is extra fuel for strain 2: exclusion of the emerging strain requires $R_2 < f(R_1)$, below $R_1$ by a margin that grows with $R_1$. Treating $R_1$ in the formula for $f$ as a free plotting variable with $a\beta_1/d$ held fixed would make $f$ decrease to $0$, but $R_1$ is a derived parameter determined by $a\beta_1/d$, so that is not a property of the model.

## Sources

- B. Pell, S. Brozak, T. Phan, F. Wu and Y. Kuang, "The emergence of a virus variant: dynamics of a competition model with cross-immunity time-delay validated by wastewater surveillance data for COVID-19", *Journal of Mathematical Biology* 86 (2023), 63, Proposition 6, <https://doi.org/10.1007/s00285-023-01900-0> (PMC10054223).
