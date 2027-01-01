# Combinatorial motion planning

- [Half-edge records for polygonal obstacles](half-edge-records-for-polygonal-obstacles.md)
- [Sweep status for vertical cell decomposition](sweep-status-for-vertical-cell-decomposition.md)
- [Plane sweep for vertical cell decomposition](plane-sweep-for-vertical-cell-decomposition.md)
- [Legal configurations of linked polyhedra](legal-configurations-of-linked-polyhedra.md)
- [The generalized mover's decision problem](generalized-mover-decision-problem.md)
- [PSPACE-hardness of motion planning for linked polyhedra](pspace-hardness-for-linked-polyhedra.md)
- [Lower bounds for planar motion planning and Sokoban](planar-motion-planning-lower-bounds.md)
- [Algebraic motion planning is in PSPACE](algebraic-motion-planning-is-in-pspace.md)
- [Time bound for motion planning by cylindrical algebraic decomposition](time-bound-for-motion-planning-by-cylindrical-algebraic-decomposition.md)
- [Deterministic time bound for Canny's roadmap algorithm](deterministic-time-bound-for-cannys-roadmap-algorithm.md)
- [Expected time bound for randomized roadmap motion planning](expected-time-bound-for-randomized-roadmap-motion-planning.md)
- [Rational polynomial predicates for motion planning](rational-polynomial-predicates.md)
- [Polynomial predicates are constant on sign-invariant regions](predicates-on-sign-invariant-regions.md)
- [Semi-algebraic motion planning queries](semialgebraic-motion-planning-queries.md)
- [Input parameters for cylindrical algebraic decomposition in motion planning](cylindrical-decomposition-input-parameters.md)
- [Binary inputs for motion planning](binary-inputs-for-motion-planning.md)

## Related topics

For the path-component criterion, see [Solvable iff joined In](../configuration-spaces-for-motion-planning/solvable-iff-joined-in.md).
The separate constraint encoding [Instance](../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/instance.md)
records no query pair. Its [Formula](../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/formula.md)
uses indexed nonpositivity tests, interpreted by [Denote](../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/denote.md).
See [M](../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/m.md) and
[D](../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/d.md) for its polynomial count and degree convention.
Its monomial [Size](../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/size.md)
counts bits for rational coefficients as part of a structural cost, not the bit length of a complete planning input.

S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
[§6.5.1, p. 302](https://lavalle.pl/planning/node303.html), illustrates the dependence of hardness
on the encoding by considering exponentially longer descriptions. The geometric parameters in
[§6.5.3, p. 305](https://lavalle.pl/planning/node306.html) describe the input to cylindrical
algebraic decomposition, not a binary format. These page numbers are those of the author's free
online version of the book; the printed edition was not checked (not read; unverified).
