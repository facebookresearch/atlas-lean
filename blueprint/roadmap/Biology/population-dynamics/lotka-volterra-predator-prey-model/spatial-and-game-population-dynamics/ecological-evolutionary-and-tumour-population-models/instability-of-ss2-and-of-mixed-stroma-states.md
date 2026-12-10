# Instability of SS2 and of mixed stroma states

This page asks which homogeneous steady states of the two-phenotype Gatenby–Gawlinski model can sit behind an invading tumour front. It examines the state with only matrix-degrading cells and the steady states in which stroma survives next to tumour cells.

In the [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md), on $x \in [0, 1]$ with zero-flux boundaries, the densities of stroma $S$, acid-producing tumour cells $T_A$, matrix-degrading tumour cells $T_M$, lactic acid $L$ and extracellular matrix $M$ obey

$$\begin{aligned}
\partial_t S &= S(1 - S) - \delta S L, \\
\partial_t T_A &= \rho_T T_A (1 - c_S S - T_A - c_{M,A} T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_A\big], \\
\partial_t T_M &= \rho_T T_M (1 - c_S S - c_{A,M} T_A - T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_M\big], \\
\partial_t L &= \rho_L (T_A - L) + \partial_x^2 L, \\
\partial_t M &= -\kappa\, T_M M,
\end{aligned}$$

with positive parameters $\delta, \rho_T, \rho_L, \Delta_T, \kappa$ and competition coefficients $c_S > 1$ (stroma on tumour), $c_{M,A}, c_{A,M} \ge 0$. The homogeneous steady states of [Steady states and SS3 coexistence trichotomy](steady-states-and-ss3-coexistence-trichotomy.md) are healthy tissue $\mathrm{SS0} = (1, 0, 0, 0, M^*)$ with arbitrary matrix level $M^*$, $\mathrm{SS1} = (0, 1, 0, 1, M^*)$ (acid producers only), $\mathrm{SS2} = (0, 0, 1, 0, 0)$ (matrix degraders only) and $\mathrm{SS3} = (0, T_A^*, T_M^*, T_A^*, 0)$ (both phenotypes, stroma and matrix eradicated). The mixed states with stroma are the remaining steady states, in which stroma coexists with tumour: SS4 (stroma with $T_A$ and nonzero matrix), SS5 $= (1, 0, 1 - c_S, 0, 0)$ (stroma with $T_M$, never feasible since $c_S > 1$) and SS6 (stroma with both $T_A$ and $T_M$). The parameter ranges studied are those of the source, with $(c_{M,A}, c_{A,M})$ swept over $[0, 2] \times [0, 2]$. Instability means that the Jacobian of the reaction terms (the system without its $x$-derivatives) at the state has an eigenvalue with positive real part. An invading front is a travelling wave that connects healthy tissue $\mathrm{SS0}$ to a stable homogeneous state describing the invaded tissue.

**Theorem.** $\mathrm{SS2}$ is unstable to stroma regrowth (eigenvalue $1$), and for the parameter ranges studied the mixed states with stroma are unstable. Hence an invading front can only connect healthy tissue to $\mathrm{SS1}$ or $\mathrm{SS3}$.

## Depends on

- [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md)
- [Steady states and SS3 coexistence trichotomy](steady-states-and-ss3-coexistence-trichotomy.md)

## Proof depends on

None.

## Expansion

Biologically, neither phenotype invades alone. Without $T_A$ the stroma is never cleared and suppresses growth ($c_S > 1$). Sustained invasion at realistic speeds therefore needs the coexistence state $\mathrm{SS3}$ behind the front, or a transient $T_A$-dominated front.

## Sources

- M. A. R. Strobl, A. L. Krause, M. Damaghi, R. Gillies, A. R. A. Anderson and P. K. Maini, "Mix and match: phenotypic coexistence as a key facilitator of cancer invasion", Bulletin of Mathematical Biology 82 (2020), 15, Section 3 and Appendix A2 (Table 2 and Fig. 7), <https://doi.org/10.1007/s11538-019-00675-0> (PMC6968991).
