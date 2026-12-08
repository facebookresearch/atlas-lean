# 1-IN-3-SAT is NP-complete

The 1-in-3-SAT decision problem belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [1-IN-3-SAT belongs to NP](one-in-three-sat-mem-np.md), and [3SAT reduces to 1-IN-3-SAT](sat3-dec-poly-many-one-red-one-in-three.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The 1-in-3-SAT decision problem](one-in-three-sat-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [1-IN-3-SAT belongs to NP](one-in-three-sat-mem-np.md)
- [3SAT reduces to 1-IN-3-SAT](sat3-dec-poly-many-one-red-one-in-three.md)
- [3SAT is NP-complete](../3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), ONE-IN-THREE 3-SAT; Thomas J. Schaefer, "The complexity of satisfiability problems" (1978).
