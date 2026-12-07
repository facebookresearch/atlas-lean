# INTERSECTION PATTERN WITH ALL DIAGONAL ENTRIES 3 is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a square matrix $A = (a_{ij})$ of natural numbers with $a_{ii} = 3$ for all $i$, decide whether there are finite sets $C_1, \dots, C_n$ with $|C_i \cap C_j| = a_{ij}$ for all $i$ and $j$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERSECTION PATTERN with all diagonal entries 3 belongs to NP](intersection-pattern-diagonal-three-mem.md), and [SAT reduces to INTERSECTION PATTERN with all diagonal entries 3](sat-dec-poly-many-one-red-intersection-p.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTERSECTION PATTERN WITH ALL DIAGONAL ENTRIES 3 as a decision problem](intersection-pattern-diagonal-three-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERSECTION PATTERN with all diagonal entries 3 belongs to NP](intersection-pattern-diagonal-three-mem.md)
- [SAT reduces to INTERSECTION PATTERN with all diagonal entries 3](sat-dec-poly-many-one-red-intersection-p.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 222, problem [SP9] INTERSECTION PATTERN (comment: remains NP-complete even if all a_ii = 3; reference: [Chvátal, 1978]).
- V. Chvátal, "Recognizing intersection patterns", Annals of Discrete Mathematics 8 (1980), 249-251, doi:10.1016/S0167-5060(08)70883-5.
