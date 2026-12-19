# Configurations of a labeled tetrahedral center

**Definition.** A configuration is the class of placements of four distinct labels on a regular tetrahedron that can be superimposed by a proper rotation, matching each label to itself. A vertex number is an address on the reference drawing; a substituent label travels with the object.

## The matching rule

Number the vertices of a fixed regular tetrahedron by $\{0,1,2,3\}$, and let $L$ be a set of four distinct labels. A placement is a bijection $p:\{0,1,2,3\}\to L$, each label used once. In this finite model the proper rotations act on the vertices as the [alternating group](../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md) $A_4$, the even permutations, and a rotation $r$ sends the label at vertex $v$ to vertex $r(v)$; no label is renamed. In terms of the new vertex address $w$, the rotated placement is $(r\cdot p)(w)=p(r^{-1}(w))$. The **configuration** of $p$ is its [orbit](../../../GroupTheory/permutation-groups/group-actions/orbit.md) under this action.

**Statement.** A placement $q$ lies in the configuration of $p$ exactly when some proper rotation $r$ superimposes the placements with each label matched to itself,

$$
q(r(v))=p(v)\qquad\text{for every vertex } v.
$$

Reflections and the renaming of labels are excluded.

## Sources

- J. S. Milne, [*Group Theory*, v4.01, ch. 4, “Orbits,” p. 58](https://www.jmilne.org/math/CourseNotes/GT.pdf#page=58): the equivalence relation of lying in the same orbit, applied here to rotations acting on placements.
- John McMurry, *Organic Chemistry*, 10th ed., [§5.1, “Enantiomers and the Tetrahedral Carbon,” Figs. 5.2–5.3](https://openstax.org/books/organic-chemistry/pages/5-1-enantiomers-and-the-tetrahedral-carbon): superposition with labels matched, and the four-distinct-substituent model.
- Dana C. Ernst, *An Inquiry-Based Approach to Abstract Algebra*, [§4.4, “Alternating Groups,” definition and Remark 4.4.1](https://math.libretexts.org/Bookshelves/Abstract_and_Geometric_Algebra/An_Inquiry-Based_Approach_to_Abstract_Algebra_%28Ernst%29/04%3A_Families_of_Groups/4.04%3A_Alternating_Groups): even permutations and the regular tetrahedron's rotation group.
