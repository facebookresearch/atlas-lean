# Two-phenotype Gatenby–Gawlinski invasion model

This page fixes the reaction–diffusion model for acid-mediated tumour invasion by two cooperating tumour phenotypes. One phenotype produces acid and the other degrades the extracellular matrix, and together they invade healthy tissue made of stroma and matrix.

**Definition.** The **two-phenotype Gatenby–Gawlinski model** describes, on a one-dimensional tissue slice $x \in [0, 1]$ with zero-flux boundaries, the nondimensional densities of stroma $S$, acid-producing tumour cells $T_A$, matrix-degrading tumour cells $T_M$, lactic acid $L$ and extracellular matrix $M$:

$$\begin{aligned}
\partial_t S &= S(1 - S) - \delta S L, \\
\partial_t T_A &= \rho_T T_A (1 - c_S S - T_A - c_{M,A} T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_A\big], \\
\partial_t T_M &= \rho_T T_M (1 - c_S S - c_{A,M} T_A - T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_M\big], \\
\partial_t L &= \rho_L (T_A - L) + \partial_x^2 L, \\
\partial_t M &= -\kappa\, T_M M,
\end{aligned}$$

with positive parameters $\delta$ (acid toxicity to stroma), $\rho_T$ (tumour growth rate), $\rho_L$ (rate of acid production and removal), $\Delta_T$ (tumour motility in the absence of matrix) and $\kappa$ (rate of matrix degradation by $T_M$), all relative to the stromal growth rate, and competition coefficients $c_S > 1$ (stroma on tumour), $c_{M,A}, c_{A,M} \ge 0$ (between the phenotypes; $c_{i,j}$ is the competition that phenotype $j$ receives from $i$, relative to the competition within one phenotype). Stroma is a biological barrier (it suppresses tumour growth and is removed only by acid, produced only by $T_A$). Matrix is a physical barrier (it blocks motility through the factor $1 - M$ and is removed only by $T_M$).

## Depends on

None.

## Proof depends on

None.

## Sources

- M. A. R. Strobl, A. L. Krause, M. Damaghi, R. Gillies, A. R. A. Anderson and P. K. Maini, "Mix and match: phenotypic coexistence as a key facilitator of cancer invasion", Bulletin of Mathematical Biology 82 (2020), 15, Section 2, Eqs. (8)–(12), <https://doi.org/10.1007/s11538-019-00675-0> (PMC6968991).
