# TWO-PROCESSOR MULTIPROCESSOR SCHEDULING is NP-complete

The decision problem TWO-PROCESSOR MULTIPROCESSOR SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR SCHEDULING with two processors belongs to NP](part-01/multiprocessor-scheduling-two-processors-4-2.md), and [SAT reduces to MULTIPROCESSOR SCHEDULING with two processors](part-01/sat-dec-poly-many-one-red-multiprocessor-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR MULTIPROCESSOR SCHEDULING as a decision problem](multiprocessor-scheduling-two-processors-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR SCHEDULING with two processors belongs to NP](part-01/multiprocessor-scheduling-two-processors-4-2.md)
- [SAT reduces to MULTIPROCESSOR SCHEDULING with two processors](part-01/sat-dec-poly-many-one-red-multiprocessor-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (comment: remains NP-complete for `m = 2`) and Section 3.2.1, p. 65 (proof by restriction to PARTITION, allowing only instances with `m = 2`).
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 3(a) (PARTITION reduces to `P2 || Cmax`).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (PARTITION).
