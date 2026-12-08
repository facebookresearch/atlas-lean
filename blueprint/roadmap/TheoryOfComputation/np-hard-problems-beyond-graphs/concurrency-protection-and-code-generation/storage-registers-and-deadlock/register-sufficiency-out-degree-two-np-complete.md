# REGISTER SUFFICIENCY (out-degree at most 2) is NP-complete

The decision problem REGISTER SUFFICIENCY (out-degree at most 2) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REGISTER SUFFICIENCY (out-degree at most 2) belongs to NP](register-sufficiency-out-degree-two-mem.md), and [SAT reduces to REGISTER SUFFICIENCY (out-degree at most 2)](sat-dec-poly-many-one-red-register-suffi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [REGISTER SUFFICIENCY (out-degree at most 2) as a decision problem](register-sufficiency-out-degree-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REGISTER SUFFICIENCY (out-degree at most 2) belongs to NP](register-sufficiency-out-degree-two-mem.md)
- [SAT reduces to REGISTER SUFFICIENCY (out-degree at most 2)](sat-dec-poly-many-one-red-register-suffi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO1] REGISTER SUFFICIENCY (comment: remains NP-complete even if all vertices of $G$ have out-degree 2 or less).
- R. Sethi, "Complete register allocation problems", SIAM Journal on Computing 4 (1975), 226-248, doi:10.1137/0204020.
