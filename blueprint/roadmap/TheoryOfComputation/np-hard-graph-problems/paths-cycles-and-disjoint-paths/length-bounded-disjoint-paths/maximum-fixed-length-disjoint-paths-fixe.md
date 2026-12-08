# MAXIMUM FIXED-LENGTH DISJOINT PATHS with fixed `K ≥ 4` is NP-complete

For every natural number $K \ge 4$, MAXIMUM FIXED-LENGTH DISJOINT PATHS with the path length
fixed to $K$ is NP-complete: the decision problem belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND42], comment; Itai, Perl and Shiloach (1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP for every fixed `K ≥ 4`](maximum-fixed-length-disjoint-paths-fixe-2.md), and [SAT reduces to MAXIMUM FIXED-LENGTH DISJOINT PATHS for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-maximum-fixed.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM FIXED-LENGTH DISJOINT PATHS with a fixed path length](fixed-length-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP for every fixed `K ≥ 4`](maximum-fixed-length-disjoint-paths-fixe-2.md)
- [SAT reduces to MAXIMUM FIXED-LENGTH DISJOINT PATHS for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-maximum-fixed.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
