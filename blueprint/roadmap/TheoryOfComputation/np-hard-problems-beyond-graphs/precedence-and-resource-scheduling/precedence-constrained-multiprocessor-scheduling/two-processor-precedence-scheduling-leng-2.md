# TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING WITH TASK LENGTHS 1 AND 2 is NP-complete

The decision problem TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING WITH TASK LENGTHS 1 AND 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING (task lengths 1 and 2) belongs to NP](two-processor-precedence-scheduling-leng-2-2.md), and [SAT reduces to TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING (task lengths 1 and 2)](sat-dec-poly-many-one-red-two-processor-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING WITH TASK LENGTHS 1 AND 2 as a decision problem](two-processor-precedence-scheduling-leng.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING (task lengths 1 and 2) belongs to NP](two-processor-precedence-scheduling-leng-2-2.md)
- [SAT reduces to TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING (task lengths 1 and 2)](sat-dec-poly-many-one-red-two-processor-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS9] PRECEDENCE CONSTRAINED SCHEDULING (comment: the `m = 2` case becomes NP-complete if both task lengths 1 and 2 are allowed).
- J. D. Ullman, "NP-complete scheduling problems", Journal of Computer and System Sciences 10 (1975), 384-393, doi:10.1016/S0022-0000(75)80008-0.
