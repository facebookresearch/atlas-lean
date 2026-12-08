# ITERATED SHUFFLE MEMBERSHIP is NP-complete

The ITERATED SHUFFLE MEMBERSHIP decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ITERATED SHUFFLE MEMBERSHIP belongs to NP](iterated-shuffle-membership-mem-np.md), and [SAT reduces to ITERATED SHUFFLE MEMBERSHIP](sat-dec-poly-many-one-red-iterated-shuff.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ITERATED SHUFFLE MEMBERSHIP as a decision problem](iterated-shuffle-membership-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ITERATED SHUFFLE MEMBERSHIP belongs to NP](iterated-shuffle-membership-mem-np.md)
- [SAT reduces to ITERATED SHUFFLE MEMBERSHIP](sat-dec-poly-many-one-red-iterated-shuff.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. K. Warmuth and D. Haussler, "On the complexity of iterated shuffle", Journal of Computer and System Sciences 28 (1984), 345-358, doi:10.1016/0022-0000(84)90018-7 (as recorded by M. Domaratzki, PhD thesis, Chapter 3, Theorem 3.2.1: "Let Σ = {a, b, c}. Given words u, v ∈ Σ*, it is NP-complete to determine whether u ∈ (⧢)*(v)").
