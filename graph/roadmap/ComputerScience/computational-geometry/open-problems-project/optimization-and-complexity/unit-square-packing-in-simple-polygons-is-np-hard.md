# Unit-square packing in simple polygons is NP-hard

Let $P$ be the closed region bounded by a [simple polygon](../../polygons-and-triangulations/simple-polygons.md). $P$ is *orthogonal* if each edge of that polygon is horizontal or vertical, *orthogonally convex* if $P \cap \ell$ is connected for every horizontal or vertical line $\ell$, and has *half-integer coordinates* if every coordinate of every vertex of that polygon is an integer multiple of $1/2$.

The [unit-square packing problem](packing-axis-parallel-unit-squares-in-a-polygon.md) is [NP-hard](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md), that is, every problem in [NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md) reduces to it by a [polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md), even when restricted to simple polygons that are orthogonal and orthogonally convex with half-integer coordinates. So the problem for all simple polygons is NP-hard as well (Abrahamsen and Stade).

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Packing axis-parallel unit squares in a simple polygon](packing-axis-parallel-unit-squares-in-a-polygon.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [NP-hardness](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [PLANAR MONOTONE RECTILINEAR 3SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/satisfiability/planar-3-sat-variants/planar-monotone-rectilinear-three-sat-np.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Remarks

The source's claims beyond the statement above. Abrahamsen and Stade state the main result for the equivalent problem with $2 \times 2$ squares: "Theorem 1. The problem $2 \times 2$-Square-Packing is NP-hard, even for orthogonally convex grid polygons", where a *grid polygon* is "an orthogonal polygon with vertices at integer coordinates" (§1). They also write: "It has been known for more than four decades that $2 \times 2$-Square-Packing is NP-hard if $P$ can have holes. This was shown in 1981 independently by Fowler, Paterson and Tanimoto […] and by Berman, Leighton and Snyder […]"; "El-Khechen, Dulieu, Iacono and van Omme […] showed that $2 \times 2$-Square-Packing into grid polygons with holes is in NP"; and "Baur and Fekete […] conjectured in 2001 that for any fixed integer $s > 1$, there is a polynomial-time algorithm to pack a maximum number of $s \times s$ squares in a simple grid polygon" (all §1). Abrahamsen and Stade cite these results and do not prove them; the wording quoted is that of the preprint arXiv:2404.09835v2.

## Sources

- M. Abrahamsen and J. Stade, "Hardness of packing, covering and partitioning simple polygons with unit squares", *SIAM Journal on Computing* 55(5), FOCS24-29–FOCS24-84, doi:[10.1137/24M171824X](https://doi.org/10.1137/24M171824X); conference version in *Proceedings of the 65th IEEE Symposium on Foundations of Computer Science* (FOCS 2024), pp. 1355–1371, doi:10.1109/FOCS61266.2024.00087; locators are to the full version arXiv:2404.09835v2, <https://arxiv.org/abs/2404.09835v2>: Abstract, §1 (the definition of orthogonally convex polygons, and Theorem 1, proved in §4.9).
- [The Open Problems Project, problem 56](https://topp.openproblem.net/p56), source file `Problems/P.000056` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Solved: proved NP-hard by Abrahamsen and Stade").
