# ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN is NP-complete

The decision problem [ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN](distributed-satisficing-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP](distributed-satisficing-mem-np.md), and [SAT reduces to ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN](sat-dec-poly-many-one-red-distributed-sa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Distributed Satisficing Dec](distributed-satisficing-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP](distributed-satisficing-mem-np.md)
- [SAT reduces to ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN](sat-dec-poly-many-one-red-distributed-sa.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Papadimitriou and Tsitsiklis (1982), Theorem 1.
