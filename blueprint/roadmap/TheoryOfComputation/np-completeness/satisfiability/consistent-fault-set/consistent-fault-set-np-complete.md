# CONSISTENT FAULT SET is in NP and polynomial-time solvable if and only if P = NP

The CONSISTENT FAULT SET decision problem belongs to NP, and it is solvable in polynomial time if and only if $\mathrm{P} = \mathrm{NP}$.

Membership is [CONSISTENT FAULT SET belongs to NP](consistent-fault-set-mem-np.md). Fujiwara and Kinoshita (1978, Problem 1 and Theorem 1) prove the second part through the minimum fault set problem, recording the result of Maheshwari and Hakimi (1976): a polynomial-time algorithm for CONSISTENT FAULT SET would give one for every problem in NP. Their argument is not a decision-preserving polynomial-time many-one reduction from SAT, so no such reduction is stated here.

## Depends on

- [CONSISTENT FAULT SET as a decision problem](consistent-fault-set-dec.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [CONSISTENT FAULT SET belongs to NP](consistent-fault-set-mem-np.md)

## Sources

- H. Fujiwara and K. Kinoshita, "On the computational complexity of system diagnosis", IEEE Transactions on Computers C-27 (1978), 881-885, doi:10.1109/TC.1978.1674966, Problem 1 (P1) and Theorem 1, recording the result of S. N. Maheshwari and S. L. Hakimi, "On models for diagnosable systems and probabilistic fault diagnosis", IEEE Transactions on Computers C-25 (1976), 228-236, doi:10.1109/TC.1976.5009249.
