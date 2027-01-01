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

- [PLANAR MONOTONE RECTILINEAR 3SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/planar-3-sat-variants/planar-monotone-rectilinear-three-sat-np.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Remarks

The source's claims beyond the statement above. Abrahamsen and Stade state their main result, Theorem 1 of §1, for squares of side $2$ in orthogonally convex grid polygons. A *grid polygon* has only horizontal and vertical edges and integer vertex coordinates. Scaling by one half turns such a polygon into one with half-integer coordinates and its packings by squares of side $2$ into packings by unit squares, and scaling back reverses this, so feasibility is preserved. Section 1 also reviews earlier work, which the paper cites and does not prove. Packing squares of side $2$ into polygons with holes was shown to be NP-hard in 1981, independently by Fowler, Paterson and Tanimoto and by Berman, Leighton and Snyder. El-Khechen, Dulieu, Iacono and van Omme showed that packing squares of side $2$ into grid polygons with holes is in NP. Baur and Fekete conjectured in 2001 that for every fixed integer $s>1$ a maximum number of squares of side $s$ can be packed into a simple grid polygon in polynomial time; Theorem 1 contradicts this for $s=2$ unless P = NP.

## Sources

- M. Abrahamsen and J. Stade, "Hardness of packing, covering and partitioning simple polygons with unit squares", *SIAM Journal on Computing* 55(5), FOCS24-29–FOCS24-84, doi:[10.1137/24M171824X](https://doi.org/10.1137/24M171824X); conference version in *Proceedings of the 65th IEEE Symposium on Foundations of Computer Science* (FOCS 2024), pp. 1355–1371, doi:10.1109/FOCS61266.2024.00087; locators are to the full version arXiv:2404.09835v2, <https://arxiv.org/abs/2404.09835v2>: Abstract, §1 (the definition of orthogonally convex polygons, and Theorem 1, proved in §4.9).
- [The Open Problems Project, problem 56](https://topp.openproblem.net/p56), source file `Problems/P.000056` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, and Status/Conjectures, which lists the problem as solved by Abrahamsen and Stade's proof of NP-hardness.
