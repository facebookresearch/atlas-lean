# Approximability of post-invasion transients

This page asks when the total densities of a community's phenotypic clusters stay close to their pre-invasion equilibrium during the transient after a similar mutant invades. That closeness condition is what makes a Lotka–Volterra approximation of the transient possible.

**Setting.** A community contains phenotypes $s' = (s_1, \dots, s_{N+1})$ (residents $s_1, \dots, s_N$ and a mutant $s_{N+1}$ that arose from $s_N$ with $|s_{N+1} - s_N| = \varepsilon_\mu$) with densities $n' = (n_1, \dots, n_{N+1})$ obeying

$$\frac{dn_i}{dt} = n_i\,F(s_i; s'; n'),$$

where the fitness-generating function $F(z; s; n)$, the per capita growth rate of a rare phenotype $z$ in a resident community with phenotypes $s = (s_1, \dots, s_N)$ in a compact one-dimensional trait space $\mathcal S$ and densities $n = (n_1, \dots, n_N)$, satisfies the source's axioms, for every $N$:

- (i) **Smoothness**: $F$ is smooth on each component $\mathcal S \times \mathcal S^N \times \mathbb R^N$ of its domain.
- (ii) **Symmetry**: $F(z; \sigma s; \sigma n) = F(z; s; n)$ for every permutation $\sigma$ of the indices.
- (iii) **Reducibility**: $F(z; (s_1, \dots, s_N); (n_1, \dots, n_{N-1}, 0)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-1}))$.
- (iv) **Exchangeability**: if $s_N = s_{N-1}$, then $F(z; (s_1, \dots, s_N); (n_1, \dots, n_N)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-2}, n_{N-1} + n_N))$.
- (v) **Bounded world**: there is $\eta > 0$ such that the dynamics eventually keep $\sum_i n_i \le \eta$; densities are restricted to $[0, \eta]^N$.

Phenotypes closer than a threshold distance $\varepsilon = \rho_\mu\varepsilon_\mu$, for a constant $\rho_\mu > 1$ (so a mutant shares its parent's cluster), are grouped into $M$ clusters, each represented by an **approximate phenotype** $s_a$ carrying the cluster's total density $m_a$; $m = (m_1, \dots, m_M)$ is the vector of these approximate-phenotype densities. Clusters are assumed well separated, and before the invasion the approximate phenotypes sit at a stable equilibrium $\breve m$. The transient is the population dynamics following the invasion, and $\|\cdot\|$ is the Euclidean norm.

**Definitions.**

- The **within-cluster difference** of phenotype $s_j$ is $\rho_j = (s_j - s_{\mathrm{cid}(j)})/\varepsilon$, its distance from the approximate phenotype $s_{\mathrm{cid}(j)}$ of its cluster, scaled by $\varepsilon$.
- $\breve F(s_i; s_a; m)$ is $F$ written as a function of the approximate phenotypes $s_a = (s_1, \dots, s_M)$ and their densities $m$.
- The **community Jacobian** at $\breve m$ is $J = \mathrm{diag}(\breve m)\,B$, where $B = (b_{ij})$ and $b_{ij} = \partial \breve F(s_i; s_a; m)/\partial m_j$ at $m = \breve m$.
- Its **leading eigenvalue** $\lambda_{\max}$ is the eigenvalue of $J$ with the largest real part; it is negative because $\breve m$ is stable.
- An approximate density is **small** when its pre-invasion value is of order $\varepsilon\rho_m$, for a fixed threshold constant $\rho_m$, and **large** otherwise.
- The **closeness condition** is $\|m - \breve m\| \le \varepsilon C_m$ throughout the transient, where $C_m$ is a positive constant independent of the population densities, determined by $\lambda_{\max}$ and by bounds on the derivatives of $F$.

**Theorem.** (Approximability) The closeness condition holds when within-cluster differences are small relative to the leading eigenvalue of the community Jacobian at $\breve m$, both when all approximate densities are large and, with a refined analysis, when some are small. That is, under this condition, $\|m - \breve m\| \le \varepsilon C_m$ during the transient after the invasion.

## Depends on

None.

## Proof depends on

None.

## Expansion

A stable hyperbolic equilibrium with leading eigenvalue bounded away from $0$ absorbs perturbations of size $O(\varepsilon)$ from the within-cluster heterogeneity. Small populations need higher-order terms because their eigenvalues approach zero.

## Sources

- H. C. Ito, U. Dieckmann, J. A. J. Metz, "Lotka–Volterra approximations for evolutionary trait-substitution processes", Journal of Mathematical Biology 80(7) (2020) 2141–2226, Theorem 2 (Sect. 4, Eqs. (4.8a)–(4.9a)) and Theorem 3 (Sect. 5, Eqs. (5.8a)–(5.9a)), <https://doi.org/10.1007/s00285-020-01493-y>, PMCID PMC7250815.
