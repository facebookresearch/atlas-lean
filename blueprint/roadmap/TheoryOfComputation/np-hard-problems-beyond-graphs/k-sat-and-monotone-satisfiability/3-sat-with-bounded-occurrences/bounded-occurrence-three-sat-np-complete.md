# 3-SAT WITH BOUNDED OCCURRENCES is NP-complete

The decision problem 3-SAT WITH BOUNDED
OCCURRENCES over bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-SAT WITH BOUNDED OCCURRENCES belongs to NP](bounded-occurrence-three-sat-mem-np.md), and [3SAT reduces to 3-SAT WITH BOUNDED OCCURRENCES](sat3-dec-poly-many-one-red-bounded-occur.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-SAT with bounded occurrences as a decision problem](bounded-occurrence-three-sat-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-SAT WITH BOUNDED OCCURRENCES belongs to NP](bounded-occurrence-three-sat-mem-np.md)
- [3SAT reduces to 3-SAT WITH BOUNDED OCCURRENCES](sat3-dec-poly-many-one-red-bounded-occur.md)
- [3SAT is NP-complete](../3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), 3-SAT with bounded occurrences; Craig A. Tovey, "A simplified NP-complete satisfiability problem" (1984).
