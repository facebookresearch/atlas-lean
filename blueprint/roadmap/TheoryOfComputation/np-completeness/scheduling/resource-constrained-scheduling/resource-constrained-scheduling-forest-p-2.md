# RESOURCE CONSTRAINED SCHEDULING with `r = 1`, `m = 2` and a forest partial order is NP-complete

RESOURCE CONSTRAINED SCHEDULING with `r = 1`, `m = 2` and a forest partial order is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESOURCE CONSTRAINED SCHEDULING with `r = 1`, `m = 2` and a forest partial order belongs to NP](resource-constrained-scheduling-forest-p-2-2.md), and [SAT reduces to RESOURCE CONSTRAINED SCHEDULING with `r = 1`, `m = 2` and a forest partial order](sat-dec-poly-many-one-red-resource-const-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RESOURCE CONSTRAINED SCHEDULING with forest precedence as a decision problem](resource-constrained-scheduling-forest-p.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RESOURCE CONSTRAINED SCHEDULING with `r = 1`, `m = 2` and a forest partial order belongs to NP](resource-constrained-scheduling-forest-p-2-2.md)
- [SAT reduces to RESOURCE CONSTRAINED SCHEDULING with `r = 1`, `m = 2` and a forest partial order](sat-dec-poly-many-one-red-resource-const-4.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SS10], comment; Garey and Johnson (1975).
