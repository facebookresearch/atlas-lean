# UNDIRECTED FLOW WITH LOWER BOUNDS remains NP-complete when non-integral flows are allowed

The decision problem [UNDIRECTED FLOW WITH LOWER BOUNDS remains NP-complete when non-integral flows are allowed](non-integral-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP when non-integral flows are allowed](undirected-flow-with-lower-bounds-non-in.md), and [SAT reduces to UNDIRECTED FLOW WITH LOWER BOUNDS when non-integral flows are allowed](sat-dec-poly-many-one-red-undirected-flo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Non Integral Dec](non-integral-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP when non-integral flows are allowed](undirected-flow-with-lower-bounds-non-in.md)
- [SAT reduces to UNDIRECTED FLOW WITH LOWER BOUNDS when non-integral flows are allowed](sat-dec-poly-many-one-red-undirected-flo.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [ND37], comment; Itai (1978).
