# Semiclassical Optimal-Transport Limit of the Universal Functional

As the semiclassical parameter tends to zero, the Levy-Lieb universal functional converges to the multimarginal optimal transport problem with Coulomb cost, which therefore rigorously identifies the strictly correlated electrons functional as the strong-coupling limit of density functional theory.

Let $N\ge2$ and let $\rho\ge0$ on $\mathbb R^3$ with $\int\rho=N$ and $\sqrt\rho\in H^1(\mathbb R^3)$. For $\hbar>0$ define

$$
F_\hbar[\rho]=\inf\Big\{\Big\langle\Psi\Big|-\frac{\hbar^2}{2}\sum_{i=1}^N\Delta_i+\sum_{1\le i<j\le N}\frac{1}{|\mathbf r_i-\mathbf r_j|}\Big|\Psi\Big\rangle:\ \Psi\mapsto\rho\Big\},
$$

the infimum over normalized antisymmetric $N$-electron wavefunctions in $H^1$ (spin included) whose one-particle density is $\rho$. Define the Coulomb optimal transport cost

$$
C[\rho]=\inf\Big\{\int_{\mathbb R^{3N}}\sum_{1\le i<j\le N}\frac{1}{|\mathbf r_i-\mathbf r_j|}\,dP(\mathbf r_1,\dots,\mathbf r_N)\Big\},
$$

the infimum over symmetric Borel probability measures $P$ on $\mathbb R^{3N}$ each of whose one-point marginals equals $\rho/N$.

**Theorem.** $C[\rho]$ is finite and attained, and

$$
\lim_{\hbar\to0^+}F_\hbar[\rho]=C[\rho].
$$

Equivalently, with $F=F_1$ and $\rho_\gamma(\mathbf r)=\gamma^3\rho(\gamma\mathbf r)$, one has $\gamma^{-1}F[\rho_\gamma]\to C[\rho]$ as $\gamma\to0^+$ (the low-density, strong-coupling limit), since $F[\rho_\gamma]=\gamma F_{\sqrt\gamma}[\rho]$.

## Context

This result places the strictly correlated electrons limit, used to build functionals for strongly correlated systems, on a rigorous footing and connects density functional theory with multimarginal optimal transport. It shows that the electron-electron repulsion dominates kinetic effects in the dilute limit exactly as the transport problem predicts.

## Depends on

None.

## Proof depends on

None.

## Expansion

The lower bound $F_\hbar[\rho]\ge C[\rho]$ holds for every $\hbar$, since dropping the nonnegative kinetic energy leaves the Coulomb energy of the $N$-point position density of $|\Psi|^2$, which is an admissible transport plan. For the upper bound one takes an optimal plan $P$, regularizes it by convolution with a smooth mollifier while restoring the exact marginal $\rho/N$, symmetrizes, and builds an antisymmetric wavefunction whose position density approximates the regularized plan, with kinetic energy of order $\hbar^2\epsilon^{-2}$ and Coulomb energy within $o(1)$ of $C[\rho]$ as the mollification scale $\epsilon\to0$; antisymmetry is accommodated with spin or with localized orthogonal factors. Choosing $\epsilon\to0$ slowly relative to $\hbar$ gives the limit. Existence of an optimal plan follows from tightness of the marginal-constrained set and lower semicontinuity of the Coulomb cost. Prerequisites are Kantorovich duality and existence theory for multimarginal transport with lower semicontinuous costs, marginal-preserving smoothing of plans, and the scaling identity $F[\rho_\gamma]=\gamma^2F^{1/\gamma}[\rho]$.

## Sources

- C. Cotar, G. Friesecke and C. Kluppelberg, Density functional theory and optimal transportation with Coulomb cost, Commun. Pure Appl. Math. 66 (2013) 548-599. [doi:10.1002/cpa.21437](https://doi.org/10.1002/cpa.21437)
- M. Lewin, Semi-classical limit of the Levy-Lieb functional in density functional theory, C. R. Math. Acad. Sci. Paris 356 (2018) 449-455. [doi:10.1016/j.crma.2018.03.002](https://doi.org/10.1016/j.crma.2018.03.002)
