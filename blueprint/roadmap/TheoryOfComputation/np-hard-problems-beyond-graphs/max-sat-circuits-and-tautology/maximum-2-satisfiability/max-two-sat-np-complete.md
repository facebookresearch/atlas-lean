# MAXIMUM 2-SATISFIABILITY is NP-complete

The decision problem MAXIMUM 2-SATISFIABILITY
over bitstrings lies in NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM 2-SATISFIABILITY belongs to NP](max-two-sat-mem-np.md), and [SAT reduces to MAXIMUM 2-SATISFIABILITY](sat-dec-poly-many-one-red-max-two-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM 2-SATISFIABILITY as a decision problem](max-two-sat-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM 2-SATISFIABILITY belongs to NP](max-two-sat-mem-np.md)
- [SAT reduces to MAXIMUM 2-SATISFIABILITY](sat-dec-poly-many-one-red-max-two-sat.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM 2-SATISFIABILITY.
