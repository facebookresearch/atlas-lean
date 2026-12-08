# FILE TRANSFER SCHEDULING is NP-complete

The decision problem FILE TRANSFER SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FILE TRANSFER SCHEDULING belongs to NP](file-transfer-scheduling-mem-np.md), and [SAT reduces to FILE TRANSFER SCHEDULING](sat-dec-poly-many-one-red-file-transfer.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FILE TRANSFER SCHEDULING as a decision problem](file-transfer-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FILE TRANSFER SCHEDULING belongs to NP](file-transfer-scheduling-mem-np.md)
- [SAT reduces to FILE TRANSFER SCHEDULING](sat-dec-poly-many-one-red-file-transfer.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. G. Coffman, Jr., M. R. Garey, D. S. Johnson and A. S. LaPaugh, "Scheduling file transfers", SIAM Journal on Computing 14(3) (1985), 744-780, doi:10.1137/0214054.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MINIMUM FILE TRANSFER SCHEDULING (the decision version of the optimization problem stated here).
- S. Nakano and T. Nishizeki, "Scheduling file transfers under port and channel constraints", ISA '91 Algorithms, Lecture Notes in Computer Science 557 (1991), 43-51, doi:10.1007/3-540-54945-5_48, Section 1 (restating the model of Coffman et al.).
