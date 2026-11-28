# PLANAR 3-DIMENSIONAL MATCHING is NP-complete

PLANAR 3-DIMENSIONAL MATCHING is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Dyer and Frieze (1986).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR 3-DIMENSIONAL MATCHING belongs to NP](planar-three-dimensional-matching-mem-np.md), and [SAT reduces to PLANAR 3-DIMENSIONAL MATCHING](sat-dec-poly-many-one-red-planar-three-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR 3-DIMENSIONAL MATCHING as a decision problem](planar-three-dimensional-matching-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR 3-DIMENSIONAL MATCHING belongs to NP](planar-three-dimensional-matching-mem-np.md)
- [SAT reduces to PLANAR 3-DIMENSIONAL MATCHING](sat-dec-poly-many-one-red-planar-three-d.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
