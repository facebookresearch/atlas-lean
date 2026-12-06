# Finite generation, finite abelianization, and Ozawa's Laplacian characterization of property (T)

Every locally compact group with Kazhdan's property (T) is compactly generated (finitely generated if discrete) with compact (finite if discrete) abelianization, inherits and passes property (T) to finite-covolume closed subgroups and quotients, is compact if also amenable, and for finitely generated discrete groups satisfies Ozawa's algebraic sum-of-squares characterization.

**Theorem (Kazhdan; Bekka–de la Harpe–Valette; Ozawa).** Let $G$ be a locally compact Hausdorff topological group.

1. (**Compact / finite generation and abelianization.**) If $G$ has property (T), then $G$ is compactly generated (in particular, finitely generated whenever $G$ is discrete), every continuous quotient $G / N$ has property (T), and the abelianization $G / \overline{[G, G]}$ is compact (finite whenever $G$ is discrete).
2. (**Finite-covolume permanence — Bekka–de la Harpe–Valette, Theorem 1.7.1.**) If $H \le G$ is a closed subgroup of finite covolume (in particular, a lattice in $G$ or a finite-index subgroup of a discrete group $G$), then $H$ has property (T) if and only if $G$ has property (T).
3. (**Amenability + property (T) = compactness.**) $G$ is both amenable and has property (T) if and only if $G$ is compact (finite whenever $G$ is discrete). In particular, no infinite discrete amenable group (such as $\mathbb{Z}$ or any infinite solvable group) has property (T).
4. (**Ozawa's algebraic equivalence.**) For any finitely generated discrete group $G$ with finite symmetric generating set $S$, $G$ has Kazhdan's property (T) if and only if its group-ring Laplacian $\Delta_S = |S| - \sum_{s \in S} s \in \mathbb{R}[G]$ satisfies $\Delta_S^2 - \lambda \Delta_S = \sum_{i=1}^k \xi_i^* \xi_i$ in $\mathbb{R}[G]$ for some $\lambda > 0$ and $\xi_1, \dots, \xi_k \in \mathbb{R}[G]$ (equivalently, the existing algebraic property (T) formulation).

**Proof outline.** For (1), taking the direct sum of quasi-regular representations $\ell^2(G / H)$ over all open compactly generated subgroups $H \le G$ produces almost-invariant vectors; a nonzero invariant vector lies in some $\ell^2(G / H)$, forcing $G / H$ finite and hence $G$ compactly generated; every unitary character of $G$ gives a $1$-dimensional representation, isolating the trivial character in the Pontryagin dual and forcing $G / \overline{[G, G]}$ compact. For (2), induction of unitary representations from a finite-covolume subgroup $H$ to $G$ preserves almost-invariant and invariant vectors. For (3), amenability gives $1_G \prec \lambda_G$ (left regular representation in $L^2(G)$), so property (T) produces a nonzero $G$-invariant function in $L^2(G)$, forcing finite Haar measure and compactness. Part (4) is Ozawa's noncommutative Positivstellensatz applied to the spectral gap of $\Delta_S$.

## Depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)
- [Kazhdan's property (T)](../../property-t-for-automorphism-groups-of-free-group/property-t.md)
- [Finitely generated group](../../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Amenable group](../../amenable-groups/is-amenable.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)

## Proof depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)
- [Kazhdan's property (T)](../../property-t-for-automorphism-groups-of-free-group/property-t.md)
- [Amenable group](../../amenable-groups/is-amenable.md)

## Sources

- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Chapter 1, Theorems 1.1.6, 1.3.1, 1.3.4, 1.3.5, and 1.7.1.
- Narutaka Ozawa, *Noncommutative real algebraic geometry of Kazhdan's property (T)*, Journal of the Institute of Mathematics of Jussieu 15 (2016), 85–90, [DOI 10.1017/S1474748014000309](https://doi.org/10.1017/S1474748014000309).
