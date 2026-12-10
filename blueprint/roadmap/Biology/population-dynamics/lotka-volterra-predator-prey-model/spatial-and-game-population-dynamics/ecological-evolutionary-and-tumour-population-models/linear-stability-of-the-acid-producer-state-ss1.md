# Linear stability of the acid-producer state SS1

This page studies the linear stability, under spatially homogeneous perturbations, of the tumour state of the two-phenotype Gatenby–Gawlinski model that has only acid-producing cells and intact matrix. It asks for which parameters this state resists perturbation.

In the [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md), on $x \in [0, 1]$ with zero-flux boundaries, the densities of stroma $S$, acid-producing tumour cells $T_A$, matrix-degrading tumour cells $T_M$, lactic acid $L$ and extracellular matrix $M$ obey

$$\begin{aligned}
\partial_t S &= S(1 - S) - \delta S L, \\
\partial_t T_A &= \rho_T T_A (1 - c_S S - T_A - c_{M,A} T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_A\big], \\
\partial_t T_M &= \rho_T T_M (1 - c_S S - c_{A,M} T_A - T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_M\big], \\
\partial_t L &= \rho_L (T_A - L) + \partial_x^2 L, \\
\partial_t M &= -\kappa\, T_M M,
\end{aligned}$$

with positive parameters $\delta$ (acid toxicity to stroma), $\rho_T$ (tumour growth rate), $\rho_L$ (rate of acid production and removal), $\Delta_T$ and $\kappa$, and competition coefficients $c_S > 1$, $c_{M,A}, c_{A,M} \ge 0$ ($c_{A,M}$ is the competition that $T_M$ receives from $T_A$). The state $\mathrm{SS1} = (0, 1, 0, 1, M^*)$, with matrix level $M^* > 0$, has acid producers only and the matrix intact. Linear stability refers to spatially homogeneous perturbations: the eigenvalues are those of the Jacobian of the reaction terms above (the system without its $x$-derivatives) at the state. One eigenvalue is zero, in the $M$ direction ([Zero matrix eigenvalue when matrix is present](zero-matrix-eigenvalue-when-matrix-is-present.md)); the transverse eigenvalues are the four others.

**Theorem.** At $\mathrm{SS1}$ the remaining four eigenvalues are $1 - \delta$ (stroma), $\rho_T(1 - c_{A,M})$ (invasion by $T_M$), $-\rho_T$ and $-\rho_L$, so all four transverse eigenvalues are negative exactly when $\delta > 1$ and $c_{A,M} > 1$.

## Depends on

- [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md)
- [Steady states and SS3 coexistence trichotomy](steady-states-and-ss3-coexistence-trichotomy.md)
- [Zero matrix eigenvalue when matrix is present](zero-matrix-eigenvalue-when-matrix-is-present.md)

## Proof depends on

None.

## Sources

- M. A. R. Strobl, A. L. Krause, M. Damaghi, R. Gillies, A. R. A. Anderson and P. K. Maini, "Mix and match: phenotypic coexistence as a key facilitator of cancer invasion", Bulletin of Mathematical Biology 82 (2020), 15, Section 3 and Appendix A2, Table 2 (row SS1), <https://doi.org/10.1007/s11538-019-00675-0> (PMC6968991).
