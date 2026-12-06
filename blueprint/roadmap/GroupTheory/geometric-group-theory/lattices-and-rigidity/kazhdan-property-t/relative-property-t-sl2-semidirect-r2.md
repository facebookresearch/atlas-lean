# Relative property (T) for the pair (SL_2(R) semidirect R^2, R^2)

The semidirect product pair $(\mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2, \mathbb{R}^2)$ — and its discrete lattice pair $(\mathrm{SL}_2(\mathbb{Z}) \ltimes \mathbb{Z}^2, \mathbb{Z}^2)$ — has Kazhdan's relative property (T), even though neither $\mathrm{SL}_2(\mathbb{R})$ nor $\mathbb{R}^2$ has property (T); this is the foundational engine of Kazhdan's proof of property (T) for higher-rank Lie groups.

Let $G$ be a locally compact group and $H \trianglelefteq G$ a closed normal subgroup (relative property (T) is defined more generally for arbitrary closed subgroups $H \le G$; we state the normal-subgroup case used below). The pair **$(G, H)$ has relative property (T)** if there exist a compact subset $Q \subseteq G$ and $\varepsilon > 0$ such that every continuous unitary representation $(\pi, \mathcal{H})$ of $G$ admitting a $(Q, \varepsilon)$-invariant vector admits a nonzero **$H$-invariant** vector $\xi_0 \in \mathcal{H}^H \setminus \{0\}$.

**Theorem (Kazhdan, 1967; Bekka–de la Harpe–Valette, Theorem 1.4.5 and Theorem 4.2.2).**

1. The continuous pair $(\mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2, \mathbb{R}^2)$ has relative property (T).
2. The discrete pair $(\mathrm{SL}_2(\mathbb{Z}) \ltimes \mathbb{Z}^2, \mathbb{Z}^2)$ has relative property (T) (even though $\mathrm{SL}_2(\mathbb{Z})$ is virtually free and $\mathbb{Z}^2$ is amenable, so neither has property (T)).

**Proof outline (spectral-measure argument on the Pontryagin dual).** Let $(\pi, \mathcal{H})$ be a continuous unitary representation of $G = \mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2$ that almost has $G$-invariant vectors, and assume for contradiction that $\mathcal{H}^{\mathbb{R}^2} = \{0\}$. By the SNAG (Stone–Naimark–Ambrose–Godement) theorem, the restriction $\pi|_{\mathbb{R}^2}$ determines a projection-valued spectral measure $P$ on the Pontryagin dual $\widehat{\mathbb{R}^2} \cong \mathbb{R}^2$ assigning zero mass to $\{0\}$ (since $\mathcal{H}^{\mathbb{R}^2} = \{0\}$). A sequence of almost-invariant unit vectors $\xi_n$ yields probability measures $\mu_n(E) = \langle P(E)\xi_n, \xi_n \rangle$ on $\mathbb{R}^2 \setminus \{0\}$ that are asymptotically $\mathrm{SL}_2(\mathbb{R})$-invariant in total variation; passing to a limit produces a finitely additive $\mathrm{SL}_2(\mathbb{R})$-invariant probability measure on $\mathbb{R}^2 \setminus \{0\}$, which pushes forward to an $\mathrm{SL}_2(\mathbb{R})$-invariant finitely additive probability measure on $\mathbb{RP}^1$. However, the action of $\mathrm{SL}_2(\mathbb{R})$ (and already of a free subgroup of $\mathrm{SL}_2(\mathbb{Z})$) on $\mathbb{RP}^1$ is paradoxical / admits no invariant mean (contradicted directly by comparing translates of a fundamental sector), giving a contradiction. For the discrete pair $(\mathrm{SL}_2(\mathbb{Z}) \ltimes \mathbb{Z}^2, \mathbb{Z}^2)$, Bekka–de la Harpe–Valette (Section 4.2, Theorem 4.2.2) give a direct proof using the spectral measure on the dual $2$-torus $\mathbb{T}^2 = \widehat{\mathbb{Z}^2}$ (and Burger's explicit Kazhdan constants).

## Depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Group action](../../../permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)

## Sources

- D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed subgroups*, Functional Analysis and Its Applications 1 (1967), 63–65, [DOI 10.1007/BF01075866](https://doi.org/10.1007/BF01075866).
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Chapter 1 (Theorem 1.4.5) and Chapter 4 (Section 4.2, Theorem 4.2.2).
