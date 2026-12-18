# Davydova-Diekmann-van Gils year-class coexistence or competitive exclusion for strict biennials

For a strictly biennial population whose two year classes compete, just above the onset of persistence the year classes coexist when competition between them is weaker than within them, and a single year class takes over when it is stronger.

Let a semelparous population have juveniles $n_1$ and adults $n_2$ with $n_1(t+1) = Rn_2(t)\varphi(I_1(t))$, $n_2(t+1) = n_1(t)\psi(I_2(t))$, where $I_k = c_{k1}n_1 + c_{k2}n_2$ with $c_{kl} \ge 0$, and $\varphi, \psi$ are smooth, positive and decreasing with $\varphi(0) = \psi(0) = 1$, $\varphi'(0) = -\varphi_1 < 0$, $\psi'(0) = -\psi_1 < 0$; $R > 0$ is the inherent net reproductive number. A year class is the cohort alternating between the two stages. Define the within-class and between-class competition strengths $W = \varphi_1c_{12} + \psi_1c_{21}$ and $B = \varphi_1c_{11} + \psi_1c_{22}$, and assume $W > 0$ and $B > 0$ (each cohort limits itself, and the cohorts interact).

**Theorem (Davydova, Diekmann and van Gils, 2003).** At $R = 1$ the extinction state loses stability, and for $R > 1$ two branches bifurcate from it: positive equilibria (both year classes present) and single-year-class period-two cycles. If $B < W$, then for $R \in (1, 1 + \delta)$, with $\delta > 0$ small, the positive equilibria are locally asymptotically stable and the single-class cycles are unstable; if $B > W$, the single-class cycles are locally asymptotically stable and the positive equilibria unstable:

$$
B < W \ \Rightarrow\ \text{stable coexistence near } R = 1, \qquad B > W \ \Rightarrow\ \text{stable single year class near } R = 1.
$$

Over two steps, near $R = 1$ the year classes behave like Lotka–Volterra competitors with self-effect proportional to $W$ and cross-effect proportional to $B$, which yields these criteria; the statements concern local stability of the bifurcating branches, not basins of attraction. The degenerate case $B = W$ is not covered and requires additional higher-order hypotheses.

## Depends on

None.

## Proof depends on

- [Convergence of the age distribution for a primitive Leslie matrix](../../../../../Biology/population-dynamics/leslie-matrix-model/tendsto-leslie-age-distribution.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Semelparous Leslie models with two stages, year classes and the interaction variables I_k.
2. Reduction near R = 1 to a two-step competition map between year classes with coefficients W and B.
3. Local stability of the bifurcating equilibria and single-class cycles; exclusion of the degenerate case B = W.

## Sources

- [N. V. Davydova, O. Diekmann and S. A. van Gils, *Year class coexistence or competitive exclusion for strict biennials?*, J. Math. Biol. 46 (2003), 95-131](https://doi.org/10.1007/s00285-002-0167-5)
- [M. G. Bulmer, *Periodical insects*, Amer. Nat. 111 (1977), 1099-1117](https://doi.org/10.1086/283240)
