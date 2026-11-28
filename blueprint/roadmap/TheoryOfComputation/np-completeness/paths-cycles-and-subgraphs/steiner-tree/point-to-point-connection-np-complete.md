# POINT-TO-POINT CONNECTION is NP-complete

POINT-TO-POINT CONNECTION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Crescenzi and Kann, MINIMUM POINT-TO-POINT CONNECTION; Li, McCormick and Simchi-Levi (1992).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POINT-TO-POINT CONNECTION belongs to NP](point-to-point-connection-mem-np.md), and [SAT reduces to POINT-TO-POINT CONNECTION](sat-dec-poly-many-one-red-point-to-point.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POINT-TO-POINT CONNECTION as a decision problem](point-to-point-connection-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POINT-TO-POINT CONNECTION belongs to NP](point-to-point-connection-mem-np.md)
- [SAT reduces to POINT-TO-POINT CONNECTION](sat-dec-poly-many-one-red-point-to-point.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
