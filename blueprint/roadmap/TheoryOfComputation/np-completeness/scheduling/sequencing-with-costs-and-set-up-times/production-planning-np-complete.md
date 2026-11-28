# PRODUCTION PLANNING is NP-complete

PRODUCTION PLANNING is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [SS21]; Florian, Lenstra, and Rinnooy Kan (1980).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRODUCTION PLANNING belongs to NP](production-planning-mem-np.md), and [SAT reduces to PRODUCTION PLANNING](sat-dec-poly-many-one-red-production-pla-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PRODUCTION PLANNING as a decision problem](production-planning-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRODUCTION PLANNING belongs to NP](production-planning-mem-np.md)
- [SAT reduces to PRODUCTION PLANNING](sat-dec-poly-many-one-red-production-pla-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
