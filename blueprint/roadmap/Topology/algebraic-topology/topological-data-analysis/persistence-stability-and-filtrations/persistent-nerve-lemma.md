# Persistent nerve lemma

For an inclusion of paracompact spaces equipped with finite good covers respecting the inclusion, the nerve-theorem homotopy equivalences commute with the induced maps on homology up to natural isomorphism, identifying the persistent homology of unions of open Euclidean balls with that of their nerves.

Let $X \subseteq X'$ be paracompact topological spaces with finite open covers $\mathcal{U} = (U_i)_{i \in I}$ of $X$ and $\mathcal{U}' = (U'_i)_{i \in I}$ of $X'$ indexed by the same finite set $I$ such that $U_i \subseteq U'_i$ for all $i \in I$ and every nonempty intersection $\bigcap_{i \in \sigma} U_i$ or $\bigcap_{i \in \sigma} U'_i$ ($\emptyset \ne \sigma \subseteq I$) is either empty or contractible. Let $\iota \colon X \hookrightarrow X'$ be the inclusion and $\tilde{\iota} \colon |N(\mathcal{U})| \hookrightarrow |N(\mathcal{U}')|$ the induced simplicial inclusion of geometric realizations. Then for every homology degree $k \ge 0$ and coefficient field $\mathbb{F}$ there exist isomorphisms $\phi_k \colon H_k(X; \mathbb{F}) \xrightarrow{\sim} H_k(|N(\mathcal{U})|; \mathbb{F})$ and $\phi'_k \colon H_k(X'; \mathbb{F}) \xrightarrow{\sim} H_k(|N(\mathcal{U}')|; \mathbb{F})$ making the diagram commute:

$$\phi'_k \circ \iota_* = \tilde{\iota}_* \circ \phi_k.$$

For a finite point set $P \subset \mathbb{R}^d$ and covers by open balls, this gives isomorphic persistent homology of the offset filtration $\{\bigcup_{p \in P} B_{\mathbb{R}^d}(p, r)\}_{r > 0}$ and of the nerves of those open-ball covers (Chazal–Oudot 2008, Lemma 3.4).

## Depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)
- [Ambient Čech complex of a point set in Euclidean space](ambient-cech-complex.md)
- [Nerve theorem for open good covers](nerve-theorem-for-open-good-covers.md)
- [Nerve theorem for compact convex covers in R^d](nerve-theorem-for-compact-convex-covers-in-r-d.md)

## Proof depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)
- [Nerve theorem for open good covers](nerve-theorem-for-open-good-covers.md)
- [Nerve theorem for compact convex covers in R^d](nerve-theorem-for-compact-convex-covers-in-r-d.md)

## Sources

- F. Chazal and S. Y. Oudot, [Towards persistence-based reconstruction in Euclidean spaces](https://doi.org/10.1145/1377676.1377719), *Proceedings of the 24th Annual Symposium on Computational Geometry (SoCG 2008)*, ACM, 2008, Lemma 3.4 (pp. 234–235).
- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter III, §III.2.
