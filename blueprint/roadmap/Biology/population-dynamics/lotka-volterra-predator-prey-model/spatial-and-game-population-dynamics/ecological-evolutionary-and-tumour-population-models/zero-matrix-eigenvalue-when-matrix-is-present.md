# Zero matrix eigenvalue when matrix is present

This page looks at the linearisation of the two-phenotype Gatenby–Gawlinski model, under spatially homogeneous perturbations, at the steady states whose matrix level is positive. It asks what happens to perturbations in the matrix direction.

In the [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md), on $x \in [0, 1]$ with zero-flux boundaries, the densities of stroma $S$, acid-producing tumour cells $T_A$, matrix-degrading tumour cells $T_M$, lactic acid $L$ and extracellular matrix $M$ obey

$$\begin{aligned}
\partial_t S &= S(1 - S) - \delta S L, \\
\partial_t T_A &= \rho_T T_A (1 - c_S S - T_A - c_{M,A} T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_A\big], \\
\partial_t T_M &= \rho_T T_M (1 - c_S S - c_{A,M} T_A - T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_M\big], \\
\partial_t L &= \rho_L (T_A - L) + \partial_x^2 L, \\
\partial_t M &= -\kappa\, T_M M,
\end{aligned}$$

with positive parameters $\delta, \rho_T, \rho_L, \Delta_T, \kappa$ and competition coefficients $c_S > 1$, $c_{M,A}, c_{A,M} \ge 0$. A state with $M^* > 0$ is a homogeneous steady state (a constant vector at which every right-hand side vanishes) whose matrix component is $M^* > 0$. Since $\kappa T_M M = 0$ there, such a state has $T_M = 0$; examples are healthy tissue $\mathrm{SS0} = (1, 0, 0, 0, M^*)$ and $\mathrm{SS1} = (0, 1, 0, 1, M^*)$ from [Steady states and SS3 coexistence trichotomy](steady-states-and-ss3-coexistence-trichotomy.md). Linear stability refers to spatially homogeneous perturbations: the eigenvalues are those of the Jacobian of the reaction terms above (the system without its $x$-derivatives) at the steady state.

**Lemma.** Every state with $M^* > 0$ has a zero eigenvalue in the $M$ direction, since without $T_M$ any matrix level is stationary; hence linear stability of such states is at best neutral along $M$ rather than strictly asymptotically stable.

## Depends on

- [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md)
- [Steady states and SS3 coexistence trichotomy](steady-states-and-ss3-coexistence-trichotomy.md)

## Proof depends on

None.

## Expansion

Without $T_M$ the front stalls once it reaches intact matrix, since without $T_M$ every matrix level is stationary (the zero eigenvalue).

## Sources

- M. A. R. Strobl, A. L. Krause, M. Damaghi, R. Gillies, A. R. A. Anderson and P. K. Maini, "Mix and match: phenotypic coexistence as a key facilitator of cancer invasion", Bulletin of Mathematical Biology 82 (2020), 15, Section 3 and Appendix A2 (Table 2), <https://doi.org/10.1007/s11538-019-00675-0> (PMC6968991).
