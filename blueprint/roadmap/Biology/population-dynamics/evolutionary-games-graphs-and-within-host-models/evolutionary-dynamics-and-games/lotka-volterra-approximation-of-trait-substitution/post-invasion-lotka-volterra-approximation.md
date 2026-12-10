# Post-invasion Lotka–Volterra approximation

This page asks when the population dynamics of a community, during the transient right after a mutant similar to one resident has invaded, can be replaced by a Lotka–Volterra model, given that the total densities of the community's phenotypic clusters change little during that transient.

**Setting.** A community contains phenotypes $s' = (s_1, \dots, s_{N+1})$ (residents $s_1, \dots, s_N$ and a mutant $s_{N+1}$ that arose from $s_N$ with $|s_{N+1} - s_N| = \varepsilon_\mu$) with densities $n' = (n_1, \dots, n_{N+1})$ obeying

$$\frac{dn_i}{dt} = n_i\,F(s_i; s'; n'),$$

where the fitness-generating function $F(z; s; n)$, the per capita growth rate of a rare phenotype $z$ in a resident community with phenotypes $s = (s_1, \dots, s_N)$ in a compact one-dimensional trait space $\mathcal S$ and densities $n = (n_1, \dots, n_N)$, satisfies the source's axioms, for every $N$:

- (i) **Smoothness**: $F$ is smooth on each component $\mathcal S \times \mathcal S^N \times \mathbb R^N$ of its domain.
- (ii) **Symmetry**: $F(z; \sigma s; \sigma n) = F(z; s; n)$ for every permutation $\sigma$ of the indices.
- (iii) **Reducibility**: $F(z; (s_1, \dots, s_N); (n_1, \dots, n_{N-1}, 0)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-1}))$.
- (iv) **Exchangeability**: if $s_N = s_{N-1}$, then $F(z; (s_1, \dots, s_N); (n_1, \dots, n_N)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-2}, n_{N-1} + n_N))$.
- (v) **Bounded world**: there is $\eta > 0$ such that the dynamics eventually keep $\sum_i n_i \le \eta$; densities are restricted to $[0, \eta]^N$.

Exchangeability with smoothness is what makes nearly identical phenotypes act almost as one; smoothness and symmetry alone do not ($F = g(z) - \sum_j n_j^2$ is smooth and symmetric but violates (iv)). Phenotypes closer than a threshold distance $\varepsilon = \rho_\mu\varepsilon_\mu$, for a constant $\rho_\mu > 1$ (so a mutant shares its parent's cluster), are grouped into $M$ clusters, each represented by an **approximate phenotype** $s_a$ carrying the cluster's total density $m_a$; $m = (m_1, \dots, m_M)$ is the vector of these approximate-phenotype densities. Clusters are assumed well separated, and before the invasion the approximate phenotypes sit at a stable equilibrium $\breve m$. The transient is the population dynamics following the invasion, and $\|\cdot\|$ is the Euclidean norm.

**Notation.** $\breve n_1, \dots, \breve n_N$ are the residents' pre-invasion equilibrium densities and $\breve n' = (\breve n_1, \dots, \breve n_N, 0)$ is the pre-invasion state (mutant absent), so $\breve n_{N+1} = 0$. $\breve F_i = F(s_i; s'; \breve n')$ is the fitness of phenotype $s_i$ at the pre-invasion state. $R_i = F(s_i; s'; n') - \breve F_i - \sum_{j=1}^{N+1} a_{ij}(n_j - \breve n_j)$ is the remainder of the linear approximation of $F$, and $\gamma_i = \breve F_i - \sum_j a_{ij}\breve n_j$ is the intrinsic growth rate of the approximating Lotka–Volterra system. $C_m$ and $C$ are positive constants independent of the population densities; $C$ bounds the second derivatives of $F$ with respect to the cluster densities, multiplied by the square of the resulting density bound. After the phenotypes are ordered so that the approximate phenotypes come first, $m' = (m_1, \dots, m_M, \varepsilon n_{M+1}, \dots, \varepsilon n_{N+1})$, and $\breve m'$ is its pre-invasion value.

**Theorem.** If during the transient after the invasion the approximate-phenotype densities stay close to their pre-invasion values, $\|m - \breve m\| \le \varepsilon C_m$, then

$$F(s_i; s'; n') = \breve F_i + \sum_{j=1}^{N+1} a_{ij}(n_j - \breve n_j) + R_i, \qquad |R_i| \le \varepsilon^2 C,$$

with $a_{ij} = \partial F(s_i; s'; n')/\partial n_j$ at the pre-invasion state, so that

$$\frac{dn_i}{dt} = n_i\Big(\gamma_i + \sum_{j=1}^{N+1}a_{ij}n_j + R_i\Big), \qquad \gamma_i = \breve F_i - \sum_j a_{ij}\breve n_j,$$

a Lotka–Volterra system up to a remainder of order $\varepsilon^2$.

## Depends on

- [Generalized Lotka–Volterra vector field](../../../replicator-and-lotka-volterra-equivalence/lv-field.md)

## Proof depends on

None.

## Expansion

Rewrite the fitness of each phenotype as a function of the approximate densities $m'$; by exchangeability and smoothness the result is again smooth, so a first-order Taylor expansion around $\breve m$ with remainder bounded by the second derivative times $\|m' - \breve m'\|^2$ gives the result once the densities move only $O(\varepsilon)$.

## Sources

- H. C. Ito, U. Dieckmann, J. A. J. Metz, "Lotka–Volterra approximations for evolutionary trait-substitution processes", Journal of Mathematical Biology 80(7) (2020) 2141–2226, Theorem 1 (Sect. 3, Eqs. (3.6a)–(3.6b)), <https://doi.org/10.1007/s00285-020-01493-y>, PMCID PMC7250815.
