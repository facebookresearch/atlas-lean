# From embedded positive planar 1-in-3-SAT to triangulation

This part of Mulzer and Rote’s proof concerns the encoding of a Boolean formula by a planar point set. Its expansion should separate these steps:

1. Establish NP-completeness for the source problem of Definition 3.2 and Proposition 3.3. Each clause has three unnegated variables and must have exactly one true variable. The input includes a rectilinear drawing of the variable–clause incidence graph: the variables lie along a line, with the clauses above or below it. Abstract planarity alone is not the input specification here.
2. Verify the boundaries and costs of the geometric pieces. Proposition 6.4 forces the boundary edges of sufficiently separated, joined pieces into a minimum-weight triangulation. The wire lemma (Lemma 6.6) and Lemmas 7.1–7.5 describe how the two states of a wire propagate and which states minimize the clause and variable costs.
3. Account for the regions outside the wires as well as the pieces. In the proof of Theorem 8.1, dynamic programming supplies the costs of triangulating the simple polygonal regions between the wires or between the wires and the convex hull. The construction gives a target weight $w$: in the satisfiable case the minimum equals $w$, and in the unsatisfiable case it is at least $w+0.0007$. Use this separation to compute the decision threshold in polynomial time, keeping the grid size polynomial.

## Depends on

- [Minimum-weight triangulation on the given vertices](minimum-weight-triangulation-on-the-given-vertices.md)
- [Variable–clause incidence graph](../../../../TheoryOfComputation/np-completeness/satisfiability/planar-3-sat-variants/incidence-graph.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Sources

- W. Mulzer and G. Rote, [“Minimum-weight triangulation is NP-hard”](https://doi.org/10.1145/1346330.1346336), *Journal of the ACM* 55(2) (2008). Locators in the [author version](https://arxiv.org/abs/cs/0601002v3): Definitions 3.1–3.2 and Proposition 3.3 (embedded source problem); §4 and Proposition 6.4 (forced edges); Lemma 6.6 and §§7–8 (wire, clause and variable costs, gap, and threshold).
