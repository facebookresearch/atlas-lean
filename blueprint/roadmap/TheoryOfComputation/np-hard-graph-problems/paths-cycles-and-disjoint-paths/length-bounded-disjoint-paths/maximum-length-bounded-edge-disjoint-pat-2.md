# MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with `K = 4` is NP-complete

The decision problem MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with `K = 4` is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

The language inherits the requirement $K \le |V|$ of the general problem, so graphs with fewer
than four vertices are rejected; padding with isolated vertices relates it to the unrestricted
input size.

Source: Bley and Neto (2010), Theorem 3 and its proof; Tovey (1984); Garey and Johnson (1979),
[ND41], comment (open there).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS belongs to NP for `K = 4`](maximum-length-bounded-edge-disjoint-pat-2-2.md), and [SAT reduces to MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS for `K = 4`](sat-dec-poly-many-one-red-maximum-length-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with a fixed length bound](fixed-bound-dec-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS belongs to NP for `K = 4`](maximum-length-bounded-edge-disjoint-pat-2-2.md)
- [SAT reduces to MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS for `K = 4`](sat-dec-poly-many-one-red-maximum-length-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
