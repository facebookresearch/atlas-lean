# PRODUCTION PLANNING remains NP-complete when all demands are equal, all set-up costs are equal, and all inventory costs are `0`

PRODUCTION PLANNING remains NP-complete when all demands are equal, all set-up costs are equal, and all inventory costs are `0`: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRODUCTION PLANNING belongs to NP when all demands are equal, all set-up costs are equal, and all inventory costs are `0`](production-planning-equal-demands-mem-np.md), and [SAT reduces to PRODUCTION PLANNING when all demands are equal, all set-up costs are equal, and all inventory costs are `0`](sat-dec-poly-many-one-red-production-pla.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PRODUCTION PLANNING with equal demands, equal set-up costs and no inventory costs as a decision problem](production-planning-equal-demands-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRODUCTION PLANNING belongs to NP when all demands are equal, all set-up costs are equal, and all inventory costs are `0`](production-planning-equal-demands-mem-np.md)
- [SAT reduces to PRODUCTION PLANNING when all demands are equal, all set-up costs are equal, and all inventory costs are `0`](sat-dec-poly-many-one-red-production-pla.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SS21], comment; Florian, Lenstra, and Rinnooy Kan (1980).
