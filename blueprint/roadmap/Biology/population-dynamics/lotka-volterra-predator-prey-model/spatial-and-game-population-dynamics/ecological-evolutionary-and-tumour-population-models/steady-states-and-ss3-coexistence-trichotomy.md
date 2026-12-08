# Steady states and SS3 coexistence trichotomy

This page lists the spatially homogeneous steady states of the two-phenotype Gatenby–Gawlinski model that describe healthy and invaded tissue. It also asks for which competition coefficients a state exists in which both tumour phenotypes are present with positive density.

In the [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md), on $x \in [0, 1]$ with zero-flux boundaries, the densities of stroma $S$, acid-producing tumour cells $T_A$, matrix-degrading tumour cells $T_M$, lactic acid $L$ and extracellular matrix $M$ obey

$$\begin{aligned}
\partial_t S &= S(1 - S) - \delta S L, \\
\partial_t T_A &= \rho_T T_A (1 - c_S S - T_A - c_{M,A} T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_A\big], \\
\partial_t T_M &= \rho_T T_M (1 - c_S S - c_{A,M} T_A - T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_M\big], \\
\partial_t L &= \rho_L (T_A - L) + \partial_x^2 L, \\
\partial_t M &= -\kappa\, T_M M,
\end{aligned}$$

with positive parameters $\delta$ (acid toxicity to stroma), $\rho_T$ (tumour growth rate), $\rho_L$ (rate of acid production and removal), $\Delta_T$ (tumour motility in the absence of matrix) and $\kappa$ (rate of matrix degradation by $T_M$), and competition coefficients $c_S > 1$ (stroma on tumour), $c_{M,A}, c_{A,M} \ge 0$ (between the phenotypes; $c_{i,j}$ is the competition that phenotype $j$ receives from $i$). A homogeneous steady state is a constant vector $(S, T_A, T_M, L, M)$ at which every right-hand side above vanishes.

**Proposition.** Besides healthy tissue $\mathrm{SS0} = (1, 0, 0, 0, M^*)$ with arbitrary matrix level $M^*$, the relevant tumour states are
- $\mathrm{SS1} = (0, 1, 0, 1, M^*)$: acid producers only, matrix intact;
- $\mathrm{SS2} = (0, 0, 1, 0, 0)$: matrix degraders only;
- $\mathrm{SS3} = \big(0,\ T_A^*,\ T_M^*,\ T_A^*,\ 0\big)$: coexistence of both phenotypes with stroma and matrix eradicated. Positive solutions $(T_A^*, T_M^*) \in (0, \infty)^2$ to the linear system $T_A + c_{M,A} T_M = 1$, $c_{A,M} T_A + T_M = 1$ exist in three cases:
  - if $c_{M,A} < 1$ and $c_{A,M} < 1$, or if $c_{M,A} > 1$ and $c_{A,M} > 1$, there is a unique positive coexistence state $T_A^* = \dfrac{1 - c_{M,A}}{1 - c_{M,A} c_{A,M}}$, $T_M^* = \dfrac{1 - c_{A,M}}{1 - c_{M,A} c_{A,M}}$;
  - if $c_{M,A} = c_{A,M} = 1$, the fractions are $0/0$ and the coexistence equilibria form the open segment $T_A^* + T_M^* = 1$ with $T_A^*, T_M^* > 0$;
  - otherwise (when $c_{M,A}$ and $c_{A,M}$ lie on opposite sides of $1$, or exactly one equals $1$), no strictly positive coexistence state exists.

This corrects an expression of the source as printed. Section 3 lists $\mathrm{SS3}$ as $\big(0, \frac{1-c_{M,A}}{1-c_{M,A}c_{A,M}}, \frac{1-c_{M,A}}{1-c_{M,A}c_{A,M}}, \frac{1-c_{M,A}}{1-c_{M,A}c_{A,M}}, 0\big)$, with the same fraction for $T_M^*$ as for $T_A^*$; but at $S = 0$ the $T_M$ equation requires $c_{A,M}T_A^* + T_M^* = 1$, so $T_M^* = 1 - c_{A,M}\frac{1-c_{M,A}}{1-c_{M,A}c_{A,M}} = \frac{1-c_{A,M}}{1-c_{M,A}c_{A,M}}$, which is also the value behind the matrix eigenvalue $\frac{\kappa(1-c_{A,M})}{c_{A,M}c_{M,A}-1} = -\kappa T_M^*$ in the source's own Table 2.

## Depends on

- [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md)

## Proof depends on

None.

## Sources

- M. A. R. Strobl, A. L. Krause, M. Damaghi, R. Gillies, A. R. A. Anderson and P. K. Maini, "Mix and match: phenotypic coexistence as a key facilitator of cancer invasion", Bulletin of Mathematical Biology 82 (2020), 15, Section 3 (steady states SS0–SS6), <https://doi.org/10.1007/s11538-019-00675-0> (PMC6968991).
