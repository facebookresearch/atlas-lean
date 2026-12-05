# Group actions

Actions of monoids and groups on sets in general: orbits, stabilizers and the orbit–stabilizer theorem, fixed points, quotients and orbit spaces, equivariant maps, invariant subsets, the conjugation action, actions on functions and pointwise actions on sets, faithful and pretransitive actions, and equidecompositions; finite and infinite permutation groups proper have their own subfields.

- [Stabilizer of a point under a group action](stabilizer-group-action.md)
- [The orbits of a group action partition the set acted on](orbits-partition.md)
- [Action of a monoid or a group on a set](group-action.md)
- [Orbit of a point under a group action](orbit.md)
- [An orbit is in bijection with the cosets of the stabilizer](orbit-in-bijection-with-cosets-of-stabilizer.md)
- [Transitive action](transitive-action.md)
- [A group action is a homomorphism to the symmetric group](action-as-homomorphism-to-symmetric-group.md)
- [The kernel of the action on cosets is the normal core](kernel-of-action-on-cosets-is-normal-core.md)
- [Burnside marks of finite groups](finite-burnside-marks/README.md)

## In Mathlib

- [Orbit–stabilizer theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L184 "MulAction.card_orbit_mul_card_stabilizer_eq_card_group")
- [Stabilizers of points in one orbit are conjugate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Basic.lean#L263 "MulAction.stabilizer_smul_eq_stabilizer_map_conj")
- [Fixed points of an element of an acting group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Defs.lean#L121 "MulAction.fixedBy")
- [Faithful action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Faithful.lean#L47 "FaithfulSMul")
- [Cayley's theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Subgroup.lean#L72 "Equiv.Perm.subgroupOfMulAction")
- [Block of a group action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Blocks.lean#L171 "MulAction.IsBlock")
- [Primitive action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Primitive.lean#L91 "MulAction.IsPreprimitive")
- [Multiply transitive action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L119 "MulAction.IsMultiplyPretransitive")
- [A transitive action on a set with at least two points is primitive if and only if point stabilizers are maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Primitive.lean#L263 "MulAction.isCoatom_stabilizer_iff_preprimitive")
- [A doubly transitive action is primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L240 "MulAction.isPreprimitive_of_is_two_pretransitive")

- [Torsors under group actions](torsors-under-group-actions/README.md)
