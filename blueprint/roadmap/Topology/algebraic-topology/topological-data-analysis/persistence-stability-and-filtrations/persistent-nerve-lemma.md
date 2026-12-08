# Persistent nerve lemma

For an inclusion of paracompact spaces equipped with finite good covers respecting the inclusion, the nerve-theorem homotopy equivalences commute with the induced maps on homology up to natural isomorphism, identifying the persistent homology of Euclidean ball unions with that of the ambient Čech filtration.

Let $X \subseteq X'$ be paracompact topological spaces with finite open covers $\mathcal{U} = (U_i)_{i \in I}$ of $X$ and $\mathcal{U}' = (U'_i)_{i \in I}$ of $X'$ indexed by the same finite set $I$ such that $U_i \subseteq U'_i$ for all $i \in I$ and every nonempty intersection $\bigcap_{i \in \sigma} U_i$ or $\bigcap_{i \in \sigma} U'_i$ ($\emptyset \ne \sigma \subseteq I$) is either empty or contractible. Let $\iota \colon X \hookrightarrow X'$ be the inclusion and $\tilde{\iota} \colon |N(\mathcal{U})| \hookrightarrow |N(\mathcal{U}')|$ the induced simplicial inclusion of geometric realizations. Then for every homology degree $k \ge 0$ and coefficient field $\mathbb{F}$ there exist isomorphisms $\phi_k \colon H_k(X; \mathbb{F}) \xrightarrow{\sim} H_k(|N(\mathcal{U})|; \mathbb{F})$ and $\phi'_k \colon H_k(X'; \mathbb{F}) \xrightarrow{\sim} H_k(|N(\mathcal{U}')|; \mathbb{F})$ making the diagram commute:

$$\phi'_k \circ \iota_* = \tilde{\iota}_* \circ \phi_k.$$

The same functorial isomorphism holds for finite covers by compact convex subsets of $\mathbb{R}^d$, so for any finite point set $P \subset \mathbb{R}^d$ the persistent homology modules of the Euclidean offset filtration $\{\bigcup_{p \in P} \bar{B}_{\mathbb{R}^d}(p, r)\}_{r \ge 0}$ and the [ambient Čech filtration](ambient-cech-complex.md) $\{\check{C}^{\mathrm{amb}}_r(P)\}_{r \ge 0}$ are isomorphic (Chazal–Oudot 2008, Lemma 3.4, stated for open balls of a finite point set).

## Depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)
- [Ambient Čech complex of a point set in Euclidean space](ambient-cech-complex.md)
- [Nerve theorem for good covers](nerve-theorem.md)

## Proof depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)
- [Nerve theorem for good covers](nerve-theorem.md)

## Sources

- F. Chazal and S. Y. Oudot, [Towards persistence-based reconstruction in Euclidean spaces](https://doi.org/10.1145/1377676.1377719), *Proceedings of the 24th Annual Symposium on Computational Geometry (SoCG 2008)*, ACM, 2008, Lemma 3.4 (pp. 234–235).
- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter III, §III.2.
