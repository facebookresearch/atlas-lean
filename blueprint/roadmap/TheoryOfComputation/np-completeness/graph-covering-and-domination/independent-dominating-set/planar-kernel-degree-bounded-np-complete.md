# KERNEL for planar digraphs with degree bounds is NP-complete

KERNEL for planar digraphs with degree bounds is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT57]; Fraenkel (1981).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KERNEL for planar digraphs with degree bounds belongs to NP](planar-kernel-degree-bounded-mem-np.md), and [SAT reduces to KERNEL for planar digraphs with degree bounds](sat-dec-poly-many-one-red-planar-kernel.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [KERNEL for planar digraphs with degree bounds as a decision problem](planar-kernel-degree-bounded-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KERNEL for planar digraphs with degree bounds belongs to NP](planar-kernel-degree-bounded-mem-np.md)
- [SAT reduces to KERNEL for planar digraphs with degree bounds](sat-dec-poly-many-one-red-planar-kernel.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
