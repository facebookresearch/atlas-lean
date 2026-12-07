# NOT-ALL-EQUAL 3-SAT is NP-complete

The decision problem NOT-ALL-EQUAL 3-SAT over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NOT-ALL-EQUAL 3-SAT belongs to NP](nae-three-sat-mem-np.md), and [SAT reduces to NOT-ALL-EQUAL 3-SAT](sat-dec-poly-many-one-red-nae-three-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NOT-ALL-EQUAL 3-SAT as a decision problem](nae-three-sat-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NOT-ALL-EQUAL 3-SAT belongs to NP](nae-three-sat-mem-np.md)
- [SAT reduces to NOT-ALL-EQUAL 3-SAT](sat-dec-poly-many-one-red-nae-three-sat.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), NOT-ALL-EQUAL 3-SAT; Thomas J. Schaefer, "The complexity of satisfiability problems" (1978).
