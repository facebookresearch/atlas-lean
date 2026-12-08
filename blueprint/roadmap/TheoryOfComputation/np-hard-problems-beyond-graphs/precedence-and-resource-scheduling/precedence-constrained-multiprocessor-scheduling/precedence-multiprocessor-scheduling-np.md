# PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING is NP-complete

The
precedence-constrained multiprocessor scheduling decision problem is in NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP](precedence-multiprocessor-scheduling-mem.md), and [SAT reduces to PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING](sat-dec-poly-many-one-red-precedence-mul.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The precedence-constrained multiprocessor scheduling decision problem](precedence-multiprocessor-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP](precedence-multiprocessor-scheduling-mem.md)
- [SAT reduces to PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING](sat-dec-poly-many-one-red-precedence-mul.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING; Jeffrey D. Ullman, "NP-complete scheduling problems" (1975).
