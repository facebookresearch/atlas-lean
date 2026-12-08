# MAXIMUM SATISFIABILITY is NP-complete

The decision problem MAXIMUM SATISFIABILITY over
bitstrings lies in NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM SATISFIABILITY belongs to NP](max-sat-mem-np.md), and [SAT reduces to MAXIMUM SATISFIABILITY](sat-dec-poly-many-one-red-max-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM SATISFIABILITY as a decision problem](max-sat-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM SATISFIABILITY belongs to NP](max-sat-mem-np.md)
- [SAT reduces to MAXIMUM SATISFIABILITY](sat-dec-poly-many-one-red-max-sat.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM SATISFIABILITY.
