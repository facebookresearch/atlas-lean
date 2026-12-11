# Configurations of a labeled tetrahedral center

**Definition.** A configuration is the class of placements of four distinct labels on a regular tetrahedron that can be superimposed by a proper rotation, matching each label to itself. A vertex number is an address on the reference drawing; a substituent label travels with the object.

## The matching rule

Fix the vertex set $V$ of a regular tetrahedron centered at the origin in three-dimensional Euclidean space, and a set $L$ of four distinct labels. A placement is a bijection $p:V\to L$. A proper rotation here is an orientation-preserving orthogonal map that sends $V$ onto itself. Write $R$ for this group. Two placements $p$ and $q$ represent the same **configuration** if there exists $r\in R$ such that, for every vertex $v$,

$$
q(r(v))=p(v).
$$

The label at $v$ ends up at $r(v)$; no label is renamed. In terms of the new vertex address $w$, the rotated placement is $(r\cdot p)(w)=p(r^{-1}(w))$. The configuration of $p$ is its [orbit](../../../GroupTheory/permutation-groups/group-actions/orbit.md) under this action. Identity, inverse, and composition of rotations give reflexivity, symmetry, and transitivity of the matching rule.

## Remarks

Allowing a reflection would change the equivalence relation, not just our viewpoint.

A 120-degree turn about a vertex and the opposite face center fixes one label and cycles the other three. Imagine instead leaving two labels fixed and interchanging the other two. That permutation reverses orientation. The [alternating group](../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md) distinguishes these cases: proper rotations induce even vertex permutations, not all permutations. The letters do not denote chemical priorities; the names of the two classes depend on the reference ordering.

## Depends on

- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)

## Proof depends on

None.

## Sources

- J. S. Milne, [*Group Theory*, v4.01, ch. 4, “Orbits,” p. 58](https://www.jmilne.org/math/CourseNotes/GT.pdf#page=58): the equivalence relation of lying in the same orbit, applied here to rotations acting on placements.
- John McMurry, *Organic Chemistry*, 10th ed., [§5.1, “Enantiomers and the Tetrahedral Carbon,” Figs. 5.2–5.3](https://openstax.org/books/organic-chemistry/pages/5-1-enantiomers-and-the-tetrahedral-carbon): superposition with labels matched, and the four-distinct-substituent model.
- Dana C. Ernst, *An Inquiry-Based Approach to Abstract Algebra*, [§4.4, “Alternating Groups,” definition and Remark 4.4.1](https://math.libretexts.org/Bookshelves/Abstract_and_Geometric_Algebra/An_Inquiry-Based_Approach_to_Abstract_Algebra_%28Ernst%29/04%3A_Families_of_Groups/4.04%3A_Alternating_Groups): even permutations and the regular tetrahedron's rotation group.
