# DEFECTIVE SORTING NETWORK is NP-complete

The decision problem [DEFECTIVE SORTING NETWORK](defective-sorting-network-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEFECTIVE SORTING NETWORK belongs to NP](defective-sorting-network-mem-np.md), and [SAT reduces to DEFECTIVE SORTING NETWORK](sat-dec-poly-many-one-red-defective-sort.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Defective Sorting Network Dec](defective-sorting-network-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEFECTIVE SORTING NETWORK belongs to NP](defective-sorting-network-mem-np.md)
- [SAT reduces to DEFECTIVE SORTING NETWORK](sat-dec-poly-many-one-red-defective-sort.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3(3) (1982), 288-300, doi:10.1016/0196-6774(82)90026-8, problem [7] DEFECTIVE SORTING NETWORK (credited there to M. O. Rabin, private communication (1981), a transformation from 3-DIMENSIONAL MATCHING; the original was not available).
- I. Parberry, "On the computational complexity of optimal sorting network verification", in *PARLE '91 Parallel Architectures and Languages Europe*, Lecture Notes in Computer Science 506 (1991), 252-269, doi:10.1007/978-3-662-25209-3_18 (problem NONSORT: "Is there an input which C does not sort?", proved NP-complete).
