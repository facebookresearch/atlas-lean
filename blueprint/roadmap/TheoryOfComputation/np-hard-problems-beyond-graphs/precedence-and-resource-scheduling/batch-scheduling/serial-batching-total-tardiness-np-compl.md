# SERIAL BATCHING, TOTAL TARDINESS is NP-complete

The decision problem SERIAL BATCHING, TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIAL-BATCHING TOTAL TARDINESS belongs to NP](serial-batching-total-tardiness-mem-np.md), and [SAT reduces to SERIAL-BATCHING TOTAL TARDINESS](sat-dec-poly-many-one-red-serial-batchin-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SERIAL BATCHING, TOTAL TARDINESS as a decision problem](serial-batching-total-tardiness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SERIAL-BATCHING TOTAL TARDINESS belongs to NP](serial-batching-total-tardiness-mem-np.md)
- [SAT reduces to SERIAL-BATCHING TOTAL TARDINESS](sat-dec-poly-many-one-red-serial-batchin-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Baptiste and A. Jouglet, "On minimizing total tardiness in a serial batching problem", RAIRO Operations Research 35(1) (2001), 107-115, doi:10.1051/ro:2001105 (the problem and its model; "This problem 1|s-batch|ΣT_i is known to be NP-Hard in the ordinary sense", citing Du and Leung).
- J. Du and J. Y.-T. Leung, "Minimizing total tardiness on one machine is NP-hard", Mathematics of Operations Research 15(3) (1990), 483-495, doi:10.1287/moor.15.3.483.
