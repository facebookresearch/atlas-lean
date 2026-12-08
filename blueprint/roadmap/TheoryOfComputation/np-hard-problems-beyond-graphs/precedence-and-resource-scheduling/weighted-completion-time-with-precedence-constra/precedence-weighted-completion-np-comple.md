# SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE is NP-complete

The decision problem
SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE on bitstrings belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP](precedence-weighted-completion-mem-np.md), and [SAT reduces to SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE](sat-dec-poly-many-one-red-precedence-wei-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE as a decision problem](precedence-weighted-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP](precedence-weighted-completion-mem-np.md)
- [SAT reduces to SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE](sat-dec-poly-many-one-red-precedence-wei-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), 1|prec|sum w_j C_j; Eugene L. Lawler, "Sequencing jobs to minimize total weighted completion time subject to precedence constraints", Annals of Discrete Mathematics 2 (1978), 75-90; Jan Karel Lenstra and Alexander H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35.
