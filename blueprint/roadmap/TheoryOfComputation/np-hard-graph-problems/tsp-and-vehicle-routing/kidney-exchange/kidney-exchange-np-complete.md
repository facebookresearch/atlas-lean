# KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L) is NP-complete

The decision problem KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L) is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it. Its instances have cycle-length bound $L \ge 3$: an instance with $L < 3$ is not
well-formed, and its encoding is rejected.

Source: D. J. Abraham, A. Blum and T. Sandholm, "Clearing algorithms for barter exchange markets:
enabling nationwide kidney exchanges", Proceedings of the 8th ACM Conference on Electronic
Commerce (EC 2007), 295-304, doi:10.1145/1250910.1250954, Theorem 1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L) belongs to NP](kidney-exchange-mem-np.md), and [SAT reduces to KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L)](sat-dec-poly-many-one-red-kidney-exchang.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L)](kidney-exchange-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L) belongs to NP](kidney-exchange-mem-np.md)
- [SAT reduces to KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L)](sat-dec-poly-many-one-red-kidney-exchang.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
