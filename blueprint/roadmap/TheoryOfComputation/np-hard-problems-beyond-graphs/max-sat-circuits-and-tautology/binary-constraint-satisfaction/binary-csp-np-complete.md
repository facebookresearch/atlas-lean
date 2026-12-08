# BINARY CONSTRAINT SATISFACTION is NP-complete

The decision problem BINARY CONSTRAINT
SATISFACTION over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BINARY CONSTRAINT SATISFACTION belongs to NP](binary-csp-mem-np.md), and [SAT reduces to BINARY CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-binary-csp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Binary constraint satisfaction as a decision problem](binary-csp-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BINARY CONSTRAINT SATISFACTION belongs to NP](binary-csp-mem-np.md)
- [SAT reduces to BINARY CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-binary-csp.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), CONSTRAINT SATISFACTION; Rina Dechter, *Constraint Processing* (2003).
