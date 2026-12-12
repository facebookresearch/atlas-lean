# Nonexistence of a Galois connection for convex polyhedra

The convex polyhedra domain admits no abstraction function forming a Galois connection with the concrete powerset: a sphere has no best upper approximation by a convex polyhedron.

Let $n \ge 2$ and let $\gamma : \mathrm{Poly}_n(\mathbb{R}) \to \mathcal{P}(\mathbb{R}^n)$ be the inclusion concretization of the [convex polyhedra abstract domain](convex-polyhedra-double-description-domain.md). A finite set $S \subseteq \mathbb{R}^n$ has a best enclosing polyhedron, its convex hull, but the unit sphere of $\mathbb{R}^n$ has none, so there exists no map $\alpha : \mathcal{P}(\mathbb{R}^n) \to \mathrm{Poly}_n(\mathbb{R})$ such that $(\alpha, \gamma)$ is a [Galois connection](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md). The page assumes $n \ge 2$; the source states the sphere example without a dimension.

## Depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Concretization-only soundness of abstract interpretation](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md)
- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Proof depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Concretization-only soundness of abstract interpretation](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md)

## Sources

- P. Cousot and N. Halbwachs, "Automatic discovery of linear restraints among variables of a program", *Proceedings of the 5th ACM POPL*, 1978, pp. 84–96, Section 4.1, <https://doi.org/10.1145/512760.512770>
- P. Cousot and R. Cousot, "Abstract interpretation frameworks", *Journal of Logic and Computation* 2(4):511–547, 1992, Section 4.3, Example 6.3 and Proposition 6.2, <https://doi.org/10.1093/logcom/2.4.511>
