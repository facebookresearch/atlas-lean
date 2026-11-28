# CONSISTENT FAULT SET is NP-complete

The CONSISTENT FAULT SET decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSISTENT FAULT SET belongs to NP](consistent-fault-set-mem-np.md), and [SAT reduces to CONSISTENT FAULT SET](sat-dec-poly-many-one-red-consistent-fau.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSISTENT FAULT SET as a decision problem](consistent-fault-set-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSISTENT FAULT SET belongs to NP](consistent-fault-set-mem-np.md)
- [SAT reduces to CONSISTENT FAULT SET](sat-dec-poly-many-one-red-consistent-fau.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Fujiwara and K. Kinoshita, "On the computational complexity of system diagnosis", IEEE Transactions on Computers C-27 (1978), 881-885, doi:10.1109/TC.1978.1674966, Problem 1 (P1) and Theorem 1, recording the result of S. N. Maheshwari and S. L. Hakimi, "On models for diagnosable systems and probabilistic fault diagnosis", IEEE Transactions on Computers C-25 (1976), 228-236, doi:10.1109/TC.1976.5009249.
