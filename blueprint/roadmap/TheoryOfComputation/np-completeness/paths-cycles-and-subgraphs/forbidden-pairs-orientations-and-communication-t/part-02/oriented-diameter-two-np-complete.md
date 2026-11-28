# ORIENTED DIAMETER is NP-complete for `K = 2`

ORIENTED DIAMETER is NP-complete for `K = 2`: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT64], comment; Chvátal and Thomassen (1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ORIENTED DIAMETER belongs to NP for `K = 2`](../part-04/oriented-diameter-two-mem-np.md), and [SAT reduces to ORIENTED DIAMETER for `K = 2`](../part-04/sat-dec-poly-many-one-red-oriented-diame.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ORIENTED DIAMETER with `K = 2` as a decision problem](oriented-diameter-two-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ORIENTED DIAMETER belongs to NP for `K = 2`](../part-04/oriented-diameter-two-mem-np.md)
- [SAT reduces to ORIENTED DIAMETER for `K = 2`](../part-04/sat-dec-poly-many-one-red-oriented-diame.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
