# Minimum-turn cycle cover in grid graphs is NP-hard

It is NP-hard to find a [cycle cover of least turn cost](minimum-turn-cycle-cover-of-a-grid-graph.md) of a planar grid graph, counting each $90^\circ$ turn as one and each $180^\circ$ U-turn as two.

## Depends on

- [Minimum-turn cycle cover of a grid graph](minimum-turn-cycle-cover-of-a-grid-graph.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [1-IN-3-SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/satisfiability/1-in-3-sat/one-in-three-sat-np-complete.md)

## Remarks

The source's claims beyond the statement above. Fekete and Krupke describe the theorem as "solving the long-standing open Problem 53 in The Open Problems Project edited by Demaine, Mitchell and O’Rourke" (Abstract), and TOPP records: "Solved: proved NP-hard by Fekete and Krupke" (Status/Conjectures). For *thin* grid graphs, which contain no induced $2 \times 2$ square, Arkin et al. show that "the problem is polynomially solvable" (TOPP, Partial and Related Results, citation omitted).

## Sources

- S. P. Fekete and D. Krupke, "Covering Tours and Cycle Covers with Turn Costs: Hardness and Approximation", *Algorithms and Complexity* (CIAC 2019), Lecture Notes in Computer Science 11485, 224–236, doi:[10.1007/978-3-030-17402-6_19](https://doi.org/10.1007/978-3-030-17402-6_19); author copy arXiv:1808.04417v2; journal version "What Goes Around Comes Around: Covering Tours and Cycle Covers with Turn Costs", *Theory of Computing Systems* 68 (2024), 1207–1238, doi:[10.1007/s00224-024-10178-8](https://doi.org/10.1007/s00224-024-10178-8), Theorem 1: "It is NP-hard to find a cycle cover with a minimum number of 90◦ turns (180◦ turns counting as two) in a grid graph.", proved "based on a reduction from One-in-three 3SAT (1-in-3SAT)" (Section 2.1).
- [The Open Problems Project, problem 53](https://topp.openproblem.net/p53), source file `Problems/P.000053` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Status/Conjectures and Partial and Related Results.
