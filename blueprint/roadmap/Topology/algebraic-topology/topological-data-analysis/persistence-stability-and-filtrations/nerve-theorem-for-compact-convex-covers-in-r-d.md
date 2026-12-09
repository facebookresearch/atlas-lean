# Nerve theorem for compact convex covers in R^d

This page concerns a finite family of compact convex subsets of Euclidean space, such as closed balls around finitely many points. It asks how the homotopy type of the union of the family compares with that of the geometric realization of the nerve of the family.

A subset of $\mathbb{R}^d$ is convex when it contains the line segment between any two of its points, and compact when it is closed and bounded. For a family $\mathcal{F} = (F_i)_{i=1}^m$, the [nerve](../simplicial-complexes-from-point-clouds/nerve.md) $N(\mathcal{F})$ is the abstract simplicial complex with vertex set $\{1, \dots, m\}$ whose simplices are the nonempty subsets $\sigma \subseteq \{1, \dots, m\}$ with $\bigcap_{i \in \sigma} F_i \neq \emptyset$. Its geometric realization is written $|N(\mathcal{F})|$, and $\simeq$ denotes homotopy equivalence of topological spaces. For points $p_1, \dots, p_m \in \mathbb{R}^d$ and a radius $r \ge 0$, $\bar{B}_{\mathbb{R}^d}(p_i, r) = \{x \in \mathbb{R}^d : \|x - p_i\| \le r\}$ is the closed Euclidean ball of radius $r$ centred at $p_i$. A Voronoi-restricted closed ball is the intersection of $\bar{B}_{\mathbb{R}^d}(p_i, r)$ with the Voronoi cell of $p_i$, the set of points of $\mathbb{R}^d$ that are at least as close to $p_i$ as to every other $p_j$.

**Theorem.** Fix integers $d \ge 1$ and $m \ge 1$, and let $\mathcal{F} = (F_i)_{i=1}^m$ be a finite family of compact convex subsets of $\mathbb{R}^d$, such as closed Euclidean balls $\bar{B}_{\mathbb{R}^d}(p_i, r)$ or Voronoi-restricted closed balls, and set $X = \bigcup_{i=1}^m F_i$. Then $|N(\mathcal{F})| \simeq X$ (providing the homotopy equivalence underlying [the deformation retraction of a planar union of disks onto its alpha shape](../../../../ComputerScience/computational-geometry/delaunay-triangulations/the-union-of-disks-deformation-retracts-to-the-alpha-shape.md)).

## Depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)

## Proof depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)

## Sources

- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter III, §III.2, Nerve Theorem (p. 59).
