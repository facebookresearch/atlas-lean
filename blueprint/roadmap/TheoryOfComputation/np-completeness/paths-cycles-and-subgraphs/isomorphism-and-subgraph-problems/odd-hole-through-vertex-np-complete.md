# ODD HOLE THROUGH A GIVEN VERTEX is NP-complete

ODD HOLE THROUGH A GIVEN VERTEX is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Bienstock (1991, 1992); Chudnovsky, Scott, Seymour and Spirkl (2020), Section 1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ODD HOLE THROUGH A GIVEN VERTEX belongs to NP](odd-hole-through-vertex-mem-np.md), and [SAT reduces to ODD HOLE THROUGH A GIVEN VERTEX](sat-dec-poly-many-one-red-odd-hole-throu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ODD HOLE THROUGH A GIVEN VERTEX as a decision problem](odd-hole-through-vertex-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ODD HOLE THROUGH A GIVEN VERTEX belongs to NP](odd-hole-through-vertex-mem-np.md)
- [SAT reduces to ODD HOLE THROUGH A GIVEN VERTEX](sat-dec-poly-many-one-red-odd-hole-throu.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
