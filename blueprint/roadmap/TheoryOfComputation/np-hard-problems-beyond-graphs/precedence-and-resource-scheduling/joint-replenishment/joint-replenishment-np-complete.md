# JOINT REPLENISHMENT (FINITE HORIZON) is NP-complete

The decision problem JOINT REPLENISHMENT (FINITE HORIZON) is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Arkin, Joneja, and Roundy (1989); Bienkowski et al. (2015).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOINT REPLENISHMENT (FINITE HORIZON) belongs to NP](joint-replenishment-mem-np.md), and [SAT reduces to JOINT REPLENISHMENT (FINITE HORIZON)](sat-dec-poly-many-one-red-joint-replenis.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem JOINT REPLENISHMENT (FINITE HORIZON)](joint-replenishment-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOINT REPLENISHMENT (FINITE HORIZON) belongs to NP](joint-replenishment-mem-np.md)
- [SAT reduces to JOINT REPLENISHMENT (FINITE HORIZON)](sat-dec-poly-many-one-red-joint-replenis.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
