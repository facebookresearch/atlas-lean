# DISTRIBUTED SATISFICING is NP-complete

The decision problem DISTRIBUTED SATISFICING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP](distributed-satisficing-mem-np.md), and [SAT reduces to ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN](sat-dec-poly-many-one-red-distributed-sa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Distributed Satisficing Dec](distributed-satisficing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP](distributed-satisficing-mem-np.md)
- [SAT reduces to ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN](sat-dec-poly-many-one-red-distributed-sa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. H. Papadimitriou and J. Tsitsiklis, "On the complexity of designing distributed protocols", Information and Control 53 (1982), 211-218, doi:10.1016/S0019-9958(82)91034-8, Section 2 (DISTRIBUTED SATISFICING) and Theorem 1.
