# ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 is NP-complete

The decision problem [ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3](ensemble-computation-non-disjoint-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 belongs to NP](ensemble-computation-non-disjoint-mem-np.md), and [SAT reduces to ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3](sat-dec-poly-many-one-red-ensemble-compu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ensemble Computation Non Disjoint Dec](ensemble-computation-non-disjoint-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 belongs to NP](ensemble-computation-non-disjoint-mem-np.md)
- [SAT reduces to ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3](sat-dec-poly-many-one-red-ensemble-compu.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [PO9], comment.
