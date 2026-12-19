# Lotka–Volterra approximation of post-invasion transients

**Setting.** A community contains phenotypes $s' = (s_1, \dots, s_{N+1})$ (residents $s_1, \dots, s_N$ and a mutant $s_{N+1}$ that arose from $s_N$ with $|s_{N+1} - s_N| = \varepsilon_\mu$) with densities $n' = (n_1, \dots, n_{N+1})$ obeying

$$\frac{dn_i}{dt} = n_i\,F(s_i; s'; n'),$$

where the fitness-generating function $F(z; s; n)$, the per capita growth rate of a rare phenotype $z$ in a resident community with phenotypes $s = (s_1, \dots, s_N)$ in a compact one-dimensional trait space $\mathcal S$ and densities $n = (n_1, \dots, n_N)$, satisfies the source's axioms (Sect. 2.1), for every $N$:

- (i) **Smoothness**: $F$ is smooth on each component $\mathcal S \times \mathcal S^N \times \mathbb R^N$ of its domain.
- (ii) **Symmetry**: $F(z; \sigma s; \sigma n) = F(z; s; n)$ for every permutation $\sigma$ of the indices.
- (iii) **Reducibility**: $F(z; (s_1, \dots, s_N); (n_1, \dots, n_{N-1}, 0)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-1}))$.
- (iv) **Exchangeability**: if $s_N = s_{N-1}$, then $F(z; (s_1, \dots, s_N); (n_1, \dots, n_N)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-2}, n_{N-1} + n_N))$.
- (v) **Bounded world**: there is $\eta > 0$ such that the dynamics eventually keep $\sum_i n_i \le \eta$; densities are restricted to $[0, \eta]^N$.

Exchangeability with smoothness is what makes nearly identical phenotypes act almost as one; smoothness and symmetry alone do not ($F = g(z) - \sum_j n_j^2$ is smooth and symmetric but violates (iv)). Phenotypes closer than a threshold distance $\varepsilon = \rho_\mu\varepsilon_\mu$, for a constant $\rho_\mu > 1$ (so a mutant shares its parent's cluster), are grouped into clusters, each represented by an **approximate phenotype** $s_a$ carrying the cluster's total density $m_a$; clusters are assumed well separated, and before the invasion the approximate phenotypes sit at a stable equilibrium $\breve m$.

**Theorem.**
1. (Lotka–Volterra approximation) If during the transient after the invasion the approximate-phenotype densities stay close to their pre-invasion values, $\|m - \breve m\| \le \varepsilon C_m$, then

$$F(s_i; s'; n') = \breve F_i + \sum_{j=1}^{N+1} a_{ij}(n_j - \breve n_j) + R_i, \qquad |R_i| \le \varepsilon^2 C,$$

with $a_{ij} = \partial F(s_i; s'; n')/\partial n_j$ at the pre-invasion state, so that

$$\frac{dn_i}{dt} = n_i\Big(\gamma_i + \sum_{j=1}^{N+1}a_{ij}n_j + R_i\Big), \qquad \gamma_i = \breve F_i - \sum_j a_{ij}\breve n_j,$$

a Lotka–Volterra system up to a remainder of order $\varepsilon^2$.
2. (Approximability) The closeness condition holds when within-cluster differences are small relative to the leading eigenvalue of the community Jacobian at $\breve m$, both when all approximate densities are large and, with a refined analysis, when some are small.
3. (Invasion implies substitution in one-dimensional trait space) Let the residents be monomorphic or, more generally, form well-separated clusters (Sect. 8, Appendix K), with $M$ approximate phenotypes, and suppose the clusters satisfy the approximability condition of Theorem 3 (Eq. (5.8a)), so that during the transient the approximate-phenotype densities $m'$ stay within $\varepsilon C'_m$ of their pre-invasion values $\breve m'$, where $C'_m = \sqrt{C_m^2 + (N + 1 - M)\eta^2}$ (Eq. (5.10b)) and $C_m$ is the constant of Theorem 3. Write $\breve F(z; s'; m')$ for $F(z; s'; n')$ expressed through the approximate-phenotype densities. Let $s_i$ be the phenotype of the mutant's cluster closest to the mutant, let $\breve F_z(s_i) = \partial F(z; s'; \breve n')/\partial z$ at $z = s_i$ be the fitness gradient at the pre-invasion state $\breve n'$, and let $C_{Fzz}$ and $C'_{Fzm}$ bound $|\partial^2 F(z; s'; n')/\partial z^2|$ and $\|\partial^2 \breve F(z; s'; m')/\partial m' \partial z\|$ during the transient, at every point $z$ between a phenotype and its cluster's representative (Eq. (8.2b); the source writes this curvature bound as $C'_{Fzz}$ there and as $C_{Fzz}$ in (8.3)). If the mutant $s_{N+1}$ satisfies the sufficient condition (8.3),

$$\breve F_z(s_i)\,(s_{N+1} - s_i) > \varepsilon^2\big[C_{Fzz} + C'_{Fzm} C'_m\big],$$

then the mutant's share $n_{N+1}/m_i$ of its cluster's density increases monotonically to $1$: the mutant excludes the other phenotypes of its cluster (its parent when the cluster is monomorphic), while the rest of the community stays near its equilibrium. (Higher-dimensional trait spaces are covered in Sect. 5.4 / Appendix I for Theorems 1–3 and Corollary 1, whereas local coexistence regions can occur around the zero fitness contour in higher dimensions.)

## Depends on

- [Singular strategy of an invasion fitness](../../../adaptive-dynamics-and-selection-mutation-models/classification-of-adaptive-dynamics-singular-str/is-singular.md)
- [Generalized Lotka–Volterra vector field](../../../replicator-dynamics-and-evolutionary-stability/replicator-and-lotka-volterra-equivalence/lv-field.md)

## Expansion

Rewrite the fitness of each phenotype as a function of the approximate densities $m'$; by exchangeability and smoothness the result is again smooth, so a first-order Taylor expansion around $\breve m$ with remainder bounded by the second derivative times $\|m' - \breve m'\|^2$ gives part 1 once the densities move only $O(\varepsilon)$. Part 2 controls that movement: a stable hyperbolic equilibrium with leading eigenvalue bounded away from $0$ absorbs perturbations of size $O(\varepsilon)$ from the within-cluster heterogeneity, while small populations need higher-order terms because their eigenvalues approach zero. In the Lotka–Volterra approximation, a mutant and its parent are nearly equivalent competitors, and the sign of the invasion fitness, of order $\varepsilon$, decides the competitive outcome on a slow time scale of order $1/\varepsilon$, giving substitution. This is the rigorous underpinning of the trait-substitution sequence used to derive the canonical equation of adaptive dynamics.

## Sources

- H. C. Ito, U. Dieckmann, J. A. J. Metz, "Lotka–Volterra approximations for evolutionary trait-substitution processes", Journal of Mathematical Biology 80(7) (2020) 2141–2226, axioms (i)–(v) of Sect. 2.1 and Eq. (2.3), Proposition 1, Lemmas 1–2, Theorem 1 (Eqs. (3.4a), (3.6a)–(3.6b)) Theorem 3 (Eqs. (5.8a), (5.9a)) and Corollary 1 (Eq. (5.10b)), Sect. 5.4 / Appendix I (higher-dimensional Theorems 1–3 and Corollary 1), and Sect. 8 / Appendix K (Eqs. (8.2a)–(8.3), invasion-implies-substitution in one-dimensional trait space), <https://doi.org/10.1007/s00285-020-01493-y>, PMCID PMC7250815.
