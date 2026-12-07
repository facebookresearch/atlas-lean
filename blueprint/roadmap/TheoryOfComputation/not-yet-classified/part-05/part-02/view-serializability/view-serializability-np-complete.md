# VIEW SERIALIZABILITY is NP-complete

Given a schedule of read and write actions of single variables by $n$ transactions, decide whether some serial schedule of the same transactions agrees with it on every final value and on the value of every read. This problem is in NP, and every NP problem reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [VIEW SERIALIZABILITY belongs to NP](view-serializability-mem-np.md), and [SAT reduces to VIEW SERIALIZABILITY](sat-dec-poly-many-one-red-view-serializa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [View Serializability Feasible](view-serializability-feasible.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [VIEW SERIALIZABILITY belongs to NP](view-serializability-mem-np.md)
- [SAT reduces to VIEW SERIALIZABILITY](sat-dec-poly-many-one-red-view-serializa.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 286-300, Section 3.
- M. Yannakakis, "Serializability by locking", J. ACM 31 (1984), 227-244.
- C. H. Papadimitriou, "The serializability of concurrent database updates", J. ACM 26 (1979), 631-653.
