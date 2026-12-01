# DEFECTIVE SORTING NETWORK is NP-complete

The decision problem [DEFECTIVE SORTING NETWORK](defective-sorting-network-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEFECTIVE SORTING NETWORK belongs to NP](defective-sorting-network-mem-np.md), and [SAT reduces to DEFECTIVE SORTING NETWORK](sat-dec-poly-many-one-red-defective-sort.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Defective Sorting Network Dec](defective-sorting-network-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEFECTIVE SORTING NETWORK belongs to NP](defective-sorting-network-mem-np.md)
- [SAT reduces to DEFECTIVE SORTING NETWORK](sat-dec-poly-many-one-red-defective-sort.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Johnson (1982), NP-completeness column, crediting Rabin (1981); Parberry (1991).
