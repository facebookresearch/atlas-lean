# PRECEDENCE CONSTRAINED SCHEDULING is NP-complete for opposing forests

PRECEDENCE CONSTRAINED SCHEDULING is NP-complete for opposing forests when the number of processors is part of the input: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [SS9]; Garey, Johnson, Tarjan and Yannakakis (1983), who also show that the problem is solvable in polynomial time for each fixed number of processors.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECEDENCE CONSTRAINED SCHEDULING belongs to NP for opposing forests](precedence-constrained-scheduling-opposi-2-2.md), and [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING for opposing forests](sat-dec-poly-many-one-red-precedence-con-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PRECEDENCE CONSTRAINED SCHEDULING for opposing forests as a decision problem](precedence-constrained-scheduling-opposi.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRECEDENCE CONSTRAINED SCHEDULING belongs to NP for opposing forests](precedence-constrained-scheduling-opposi-2-2.md)
- [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING for opposing forests](sat-dec-poly-many-one-red-precedence-con-5.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
