# Unit-square packing in simple polygons is NP-hard

The [unit-square packing problem](packing-axis-parallel-unit-squares-in-a-polygon.md) is NP-hard, that is, every problem in [NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md) reduces to it by a polynomial-time many-one reduction, even when the polygon is restricted to orthogonal, orthogonally convex polygons with half-integer vertex coordinates. Since that subclass consists of simple polygons, the problem for general simple polygons is NP-hard as well (Abrahamsen and Stade).

## Depends on

- [Packing axis-parallel unit squares in a polygon](packing-axis-parallel-unit-squares-in-a-polygon.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Remarks

The source's claims beyond the statement above. Abrahamsen and Stade state the main result for the equivalent problem with $2 \times 2$ squares: "Theorem 1. The problem $2 \times 2$-Square-Packing is NP-hard, even for orthogonally convex grid polygons", where a grid polygon is "an orthogonal polygon with vertices at integer coordinates" (§1), and their abstract states: "We show that packing axis-aligned unit squares into a simple polygon $P$ is NP-hard, even when $P$ is an orthogonal and orthogonally convex polygon with half-integer coordinates" (Abstract). The problem list records: "The problem is known to be NP-hard for polygons with holes, even if the polygon is an orthogonal polygon with all coordinates being multiples of $1/2$. Recently this version of the problem was shown to be in NP, making it NP-complete", and that Baur and Fekete "conjecture the problem to be polynomially solvable" (TOPP 56, Partial and Related Results and Appearances).

## Sources

- M. Abrahamsen and J. Stade, "Hardness of packing, covering and partitioning simple polygons with unit squares", *SIAM Journal on Computing*, doi:[10.1137/24M171824X](https://doi.org/10.1137/24M171824X); conference version in *Proceedings of the 65th IEEE Symposium on Foundations of Computer Science* (FOCS 2024); full version arXiv:2404.09835v2, <https://arxiv.org/abs/2404.09835v2>: Abstract and §1, Theorem 1 (proved in §4.9).
- [The Open Problems Project, problem 56](https://topp.openproblem.net/p56), source file `Problems/P.000056` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Solved: proved NP-hard by Abrahamsen and Stade"), Partial and Related Results and Appearances.
