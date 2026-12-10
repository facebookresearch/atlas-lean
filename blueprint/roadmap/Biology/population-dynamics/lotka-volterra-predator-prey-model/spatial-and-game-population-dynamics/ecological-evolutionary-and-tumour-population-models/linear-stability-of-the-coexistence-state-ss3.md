# Linear stability of the coexistence state SS3

This page studies the linear stability, under spatially homogeneous perturbations, of the state of the two-phenotype Gatenby–Gawlinski model in which both tumour phenotypes coexist and stroma and matrix are gone. It asks for which competition and toxicity parameters this state is stable.

In the [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md), on $x \in [0, 1]$ with zero-flux boundaries, the densities of stroma $S$, acid-producing tumour cells $T_A$, matrix-degrading tumour cells $T_M$, lactic acid $L$ and extracellular matrix $M$ obey

$$\begin{aligned}
\partial_t S &= S(1 - S) - \delta S L, \\
\partial_t T_A &= \rho_T T_A (1 - c_S S - T_A - c_{M,A} T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_A\big], \\
\partial_t T_M &= \rho_T T_M (1 - c_S S - c_{A,M} T_A - T_M) + \Delta_T\, \partial_x\big[(1 - M)\, \partial_x T_M\big], \\
\partial_t L &= \rho_L (T_A - L) + \partial_x^2 L, \\
\partial_t M &= -\kappa\, T_M M,
\end{aligned}$$

with positive parameters $\delta$ (acid toxicity to stroma), $\rho_T$ (tumour growth rate), $\rho_L$, $\Delta_T$ and $\kappa$ (rate of matrix degradation by $T_M$), and competition coefficients $c_S > 1$, $c_{M,A}, c_{A,M} \ge 0$ ($c_{i,j}$ is the competition that phenotype $j$ receives from $i$). The coexistence state is $\mathrm{SS3} = \big(0,\ T_A^*,\ T_M^*,\ T_A^*,\ 0\big)$, where $(T_A^*, T_M^*)$ is a positive solution of $T_A + c_{M,A} T_M = 1$, $c_{A,M} T_A + T_M = 1$. When $c_{M,A}, c_{A,M} \ne 1$ it exists exactly in the cases of [Steady states and SS3 coexistence trichotomy](steady-states-and-ss3-coexistence-trichotomy.md), with $T_A^* = \dfrac{1 - c_{M,A}}{1 - c_{M,A} c_{A,M}}$ and $T_M^* = \dfrac{1 - c_{A,M}}{1 - c_{M,A} c_{A,M}}$. Linear stability refers to spatially homogeneous perturbations: the eigenvalues are those of the Jacobian of the reaction terms above (the system without its $x$-derivatives) at the state, and the state is linearly asymptotically stable when all of them have negative real part. The stroma eigenvalue is the eigenvalue in the $S$ direction, and the matrix eigenvalue is the derivative of the $M$ reaction term in $M$. The $(T_A, T_M)$ block is the Lotka–Volterra competition Jacobian $\rho_T\begin{pmatrix} -T_A^* & -c_{M,A} T_A^* \\ -c_{A,M} T_M^* & -T_M^* \end{pmatrix}$ of the $T_A$ and $T_M$ reaction terms at $S = 0$.

**Theorem.** When $\mathrm{SS3}$ exists with $c_{M,A}, c_{A,M} \ne 1$, the stroma eigenvalue is negative exactly when $\delta T_A^* > 1$, the matrix eigenvalue is $-\kappa T_M^* < 0$, and the $(T_A, T_M)$ block is the Lotka–Volterra competition Jacobian, which has both eigenvalues negative when $c_{A,M} < 1$ and $c_{M,A} < 1$ and is a saddle when $c_{A,M} > 1$ and $c_{M,A} > 1$; thus $\mathrm{SS3}$ is linearly asymptotically stable exactly when $c_{A,M} < 1$, $c_{M,A} < 1$ and $\delta T_A^* > 1$ (along the singular line $c_{A,M} = c_{M,A} = 1$ there is an additional zero eigenvalue along $T_A + T_M = 1$).

This corrects an expression of the source as printed. Table 2 (Appendix A2) prints the $\mathrm{SS3}$ stroma eigenvalue as $\frac{\rho_T(1 + c_{M,A}\delta - c_{A,M}c_{M,A} - \delta)}{1 - c_{A,M}c_{M,A}}$; but the stroma equation, $\partial_t S = S(1-S) - \delta SL$, carries no factor $\rho_T$, and its derivative in $S$ at $S = 0$, $L = T_A^*$ is $1 - \delta T_A^* = \frac{1 + c_{M,A}\delta - c_{A,M}c_{M,A} - \delta}{1 - c_{A,M}c_{M,A}}$. Since $\rho_T > 0$ the sign, and so the stability conclusion, is the same.

## Depends on

- [Two-phenotype Gatenby–Gawlinski invasion model](two-phenotype-gatenby-gawlinski-invasion-model.md)
- [Steady states and SS3 coexistence trichotomy](steady-states-and-ss3-coexistence-trichotomy.md)

## Proof depends on

None.

## Expansion

Away from the front, $S$, $L$ and $M$ are slaved, and the tumour block reduces to two-species Lotka–Volterra competition with identical growth rates and carrying capacities. Weak mutual competition ($c_{A,M}, c_{M,A} < 1$) gives stable coexistence. $c_{A,M} > 1 > c_{M,A}$ lets acid producers exclude matrix degraders, and the reverse gives exclusion of acid producers. When both exceed one the coexistence state is a saddle whose stable manifold separates the exclusion basins, so the outcome depends on initial conditions and is structurally unstable along $c_{A,M} = c_{M,A}$.

## Sources

- M. A. R. Strobl, A. L. Krause, M. Damaghi, R. Gillies, A. R. A. Anderson and P. K. Maini, "Mix and match: phenotypic coexistence as a key facilitator of cancer invasion", Bulletin of Mathematical Biology 82 (2020), 15, Section 3 and Appendix A2, Table 2 (row SS3), <https://doi.org/10.1007/s11538-019-00675-0> (PMC6968991).
