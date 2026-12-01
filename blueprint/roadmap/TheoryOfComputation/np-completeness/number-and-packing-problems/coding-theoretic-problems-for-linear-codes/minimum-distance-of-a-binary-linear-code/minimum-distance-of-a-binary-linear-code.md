# MINIMUM DISTANCE OF A BINARY LINEAR CODE is NP-complete

The decision problem [MINIMUM DISTANCE OF A BINARY LINEAR CODE](minimum-distance-binary-linear-code-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP](minimum-distance-binary-linear-code-mem.md), and [SAT reduces to MINIMUM DISTANCE OF A BINARY LINEAR CODE](sat-dec-poly-many-one-red-minimum-distan.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Distance Binary Linear Code Dec](minimum-distance-binary-linear-code-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP](minimum-distance-binary-linear-code-mem.md)
- [SAT reduces to MINIMUM DISTANCE OF A BINARY LINEAR CODE](sat-dec-poly-many-one-red-minimum-distan.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MS7], comment; Vardy (1997).
