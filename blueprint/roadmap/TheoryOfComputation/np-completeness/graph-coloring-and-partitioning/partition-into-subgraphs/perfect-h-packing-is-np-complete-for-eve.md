# PERFECT H-PACKING is NP-complete for every fixed `H` with a connected component of at least 3 vertices

Fix a pattern graph `H` with `m` vertices and edge list `hs : List (ℕ × ℕ)` satisfying `ValidPattern m hs`. Thus `H` has a connected component with at least three vertices. For each such fixed graph, the decision problem `perfectHPackingDec m hs` is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERFECT H-PACKING belongs to NP for every fixed `H` with a connected component of at least 3 vertices](perfect-hpacking-mem-np.md), and [SAT reduces to PERFECT H-PACKING for every fixed `H` with a connected component of at least 3 vertices](sat-dec-poly-many-one-red-perfect-hpacki.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Perfect HPacking Dec](perfect-hpacking-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERFECT H-PACKING belongs to NP for every fixed `H` with a connected component of at least 3 vertices](perfect-hpacking-mem-np.md)
- [SAT reduces to PERFECT H-PACKING for every fixed `H` with a connected component of at least 3 vertices](sat-dec-poly-many-one-red-perfect-hpacki.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kirkpatrick and Hell (1978); Garey and Johnson (1979), comment to [GT12].
