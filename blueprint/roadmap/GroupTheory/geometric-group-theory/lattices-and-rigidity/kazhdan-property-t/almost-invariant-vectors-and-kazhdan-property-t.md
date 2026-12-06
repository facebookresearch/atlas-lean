# Almost-invariant vectors and Kazhdan's property (T) for locally compact groups

A locally compact topological group $G$ has Kazhdan's property (T) if every continuous unitary representation of $G$ on a Hilbert space that admits almost-invariant unit vectors over compact subsets already admits a nonzero $G$-invariant vector, extending the algebraic Laplacian formulation for finitely generated discrete groups to general locally compact groups.

Let $G$ be a locally compact Hausdorff topological group, and let $(\pi, \mathcal{H})$ be a strongly continuous unitary representation of $G$ on a complex Hilbert space $\mathcal{H}$.

**Definition (Kazhdan, 1967; Bekka–de la Harpe–Valette, Definition 1.1.3).**

1. (**Almost-invariant vectors.**) Given a compact subset $Q \subseteq G$ and $\varepsilon > 0$, a vector $\xi \in \mathcal{H}$ is **$(Q, \varepsilon)$-invariant** if

    $$
    \sup_{g \in Q} \|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|
    $$

    (equivalently $\xi \ne 0$ and $\|\pi(g)\xi - \xi\| < \varepsilon$ for all $g \in Q$ after normalizing $\|\xi\| = 1$). The representation $(\pi, \mathcal{H})$ **almost has invariant vectors** (written $1_G \prec \pi$) if it admits a $(Q, \varepsilon)$-invariant vector for every compact $Q \subseteq G$ and every $\varepsilon > 0$.

2. (**Kazhdan pair.**) A pair $(Q, \varepsilon)$ with $Q \subseteq G$ compact and $\varepsilon > 0$ is a **Kazhdan pair** for $G$ if every continuous unitary representation $(\pi, \mathcal{H})$ of $G$ admitting a $(Q, \varepsilon)$-invariant vector admits a nonzero invariant vector $\xi_0 \in \mathcal{H}^G \setminus \{0\}$.

3. (**Kazhdan's property (T).**) $G$ has **Kazhdan's property (T)** if $G$ admits a Kazhdan pair $(Q, \varepsilon)$ — equivalently, every strongly continuous unitary representation of $G$ that almost has invariant vectors has a nonzero $G$-invariant vector (meaning the trivial representation $1_G$ is isolated in the unitary dual $\widehat{G}$ with the Fell topology).

For a finitely generated discrete group, this topological definition agrees with the spectral-gap / Laplacian-sum-of-squares characterization (see the companion Ozawa equivalence page).

## Background

- [Kazhdan's property (T)](../../property-t-for-automorphism-groups-of-free-group/property-t.md): the algebraic sum-of-squares characterization for finitely generated discrete groups.

## Depends on

- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)
- [Subgroup](../../../group-basics/subgroup.md)

## Proof depends on

None.

## Sources

- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Chapter 1, Section 1.1 (Definition 1.1.3).
- D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed subgroups*, Functional Analysis and Its Applications 1 (1967), 63–65, [DOI 10.1007/BF01075866](https://doi.org/10.1007/BF01075866).
