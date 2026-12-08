# MINIMUM FILL-IN (CHORDAL COMPLETION) is NP-complete

The decision problem
MINIMUM FILL-IN lies in NP, and every decision problem in NP has a polynomial-time many-one
reduction to MINIMUM FILL-IN.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM FILL-IN (CHORDAL COMPLETION) belongs to NP](minimum-fill-in-mem-np.md), and [SAT reduces to MINIMUM FILL-IN (CHORDAL COMPLETION)](sat-dec-poly-many-one-red-minimum-fill-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The MINIMUM FILL-IN (CHORDAL COMPLETION) problem](minimum-fill-in-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM FILL-IN (CHORDAL COMPLETION) belongs to NP](minimum-fill-in-mem-np.md)
- [SAT reduces to MINIMUM FILL-IN (CHORDAL COMPLETION)](sat-dec-poly-many-one-red-minimum-fill-i.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MINIMUM FILL-IN; Mihalis Yannakakis, "Computing the minimum fill-in is NP-complete" (1981).
