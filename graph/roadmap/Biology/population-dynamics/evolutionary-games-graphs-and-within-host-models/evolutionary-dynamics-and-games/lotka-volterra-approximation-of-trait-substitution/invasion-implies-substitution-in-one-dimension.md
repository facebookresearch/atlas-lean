# Invasion implies substitution in one dimension

This page asks what happens to a mutant that invades a community in a one-dimensional trait space when the residents form well-separated phenotypic clusters. It asks whether the mutant ousts the other phenotypes of its cluster, and under what condition on the fitness gradient.

**Setting.** A community contains phenotypes $s' = (s_1, \dots, s_{N+1})$ (residents $s_1, \dots, s_N$ and a mutant $s_{N+1}$ that arose from $s_N$ with $|s_{N+1} - s_N| = \varepsilon_\mu$) with densities $n' = (n_1, \dots, n_{N+1})$ obeying

$$\frac{dn_i}{dt} = n_i\,F(s_i; s'; n'),$$

where the fitness-generating function $F(z; s; n)$, the per capita growth rate of a rare phenotype $z$ in a resident community with phenotypes $s = (s_1, \dots, s_N)$ in a compact one-dimensional trait space $\mathcal S$ and densities $n = (n_1, \dots, n_N)$, satisfies the source's axioms, for every $N$:

- (i) **Smoothness**: $F$ is smooth on each component $\mathcal S \times \mathcal S^N \times \mathbb R^N$ of its domain.
- (ii) **Symmetry**: $F(z; \sigma s; \sigma n) = F(z; s; n)$ for every permutation $\sigma$ of the indices.
- (iii) **Reducibility**: $F(z; (s_1, \dots, s_N); (n_1, \dots, n_{N-1}, 0)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-1}))$.
- (iv) **Exchangeability**: if $s_N = s_{N-1}$, then $F(z; (s_1, \dots, s_N); (n_1, \dots, n_N)) = F(z; (s_1, \dots, s_{N-1}); (n_1, \dots, n_{N-2}, n_{N-1} + n_N))$.
- (v) **Bounded world**: there is $\eta > 0$ such that the dynamics eventually keep $\sum_i n_i \le \eta$; densities are restricted to $[0, \eta]^N$.

Phenotypes closer than a threshold distance $\varepsilon = \rho_\mu\varepsilon_\mu$, for a constant $\rho_\mu > 1$ (so a mutant shares its parent's cluster), are grouped into clusters, each represented by an **approximate phenotype** carrying the cluster's total density. The residents are monomorphic or, more generally, form well-separated clusters, with $M$ approximate phenotypes. After the phenotypes are ordered so that the approximate phenotypes come first, $m' = (m_1, \dots, m_M, \varepsilon n_{M+1}, \dots, \varepsilon n_{N+1})$ denotes the approximate-phenotype densities, with $m_1, \dots, m_M$ the clusters' total densities. $\breve m'$ is the value of $m'$ at the pre-invasion state $\breve n'$, where the mutant is absent and the residents are at equilibrium.

**Hypotheses and notation.**

- The clusters satisfy the approximability condition of [Approximability of post-invasion transients](approximability-of-post-invasion-transients.md), so that during the transient after the invasion the clusters' total densities $m = (m_1, \dots, m_M)$ stay within $\varepsilon C_m$ of their pre-invasion equilibrium values $\breve m$, that is $\|m - \breve m\| \le \varepsilon C_m$, where $C_m$ is a positive constant independent of the population densities and $\|\cdot\|$ is the Euclidean norm. Hence, during the transient, $\|m' - \breve m'\| \le \varepsilon C'_m$, where $C'_m = \sqrt{C_m^2 + (N + 1 - M)\eta^2}$.
- $\breve F(z; s'; m')$ denotes $F(z; s'; n')$ expressed through the approximate-phenotype densities.
- $s_i$ is the phenotype of the mutant's cluster closest to the mutant, and $m_i$ is the total density of the mutant's cluster.
- $\breve F_z(s_i) = \partial F(z; s'; \breve n')/\partial z$ at $z = s_i$ is the fitness gradient at the pre-invasion state $\breve n'$.
- $C_{Fzz}$ and $C'_{Fzm}$ bound $|\partial^2 F(z; s'; n')/\partial z^2|$ and $\|\partial^2 \breve F(z; s'; m')/\partial m' \partial z\|$ during the transient, at every point $z$ between a phenotype and its cluster's representative.

**Theorem.** If the mutant $s_{N+1}$ satisfies the sufficient condition (8.3),

$$\breve F_z(s_i)\,(s_{N+1} - s_i) > \varepsilon^2\big[C_{Fzz} + C'_{Fzm} C'_m\big],$$

then the mutant's share $n_{N+1}/m_i$ of its cluster's density increases monotonically to $1$: the mutant excludes the other phenotypes of its cluster (its parent when the cluster is monomorphic), while the rest of the community stays near its equilibrium.

In higher-dimensional trait spaces, local coexistence regions can occur around the zero fitness contour.

## Depends on

- [Approximability of post-invasion transients](approximability-of-post-invasion-transients.md)
- [Singular strategy of an invasion fitness](../../../classification-of-adaptive-dynamics-singular-str/is-singular.md)

## Proof depends on

- [Post-invasion Lotka–Volterra approximation](post-invasion-lotka-volterra-approximation.md)

## Remarks

The source's claims beyond the statement above. Invasion-implies-substitution makes evolution proceed by trait-substitution sequences, which the canonical equation of adaptive dynamics describes (Introduction, second paragraph; Sect. 8 extends the theorem).

## Sources

- H. C. Ito, U. Dieckmann, J. A. J. Metz, "Lotka–Volterra approximations for evolutionary trait-substitution processes", Journal of Mathematical Biology 80(7) (2020) 2141–2226, Introduction (second paragraph), axioms (i)–(v) of Sect. 2.1 and Eq. (2.3), Theorem 3 (Eq. (5.8a)), Lemma 2 and Corollary 1 (Eq. (5.10b)), Sect. 8 / Appendix K (Eqs. (8.2a)–(8.3)), <https://doi.org/10.1007/s00285-020-01493-y>, PMCID PMC7250815.
