# SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q] is NP-complete

The decision problem [SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q]](quadratic-equations-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q) belongs to NP](quadratic-equations-mem-np.md), and [SAT reduces to SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q)](sat-dec-poly-many-one-red-quadratic-equa-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Equations Dec](quadratic-equations-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q) belongs to NP](quadratic-equations-mem-np.md)
- [SAT reduces to SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q)](sat-dec-poly-many-one-red-quadratic-equa-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[Q] (decision version).
- J. Håstad, S. Phillips and S. Safra, "A well-characterized approximation problem", Information Processing Letters 47 (1993), 301-305, doi:10.1016/0020-0190(93)90076-L, Theorem 4.2 (for every fixed prime `p`, deciding whether all equations of an instance can be satisfied simultaneously is NP-complete).
