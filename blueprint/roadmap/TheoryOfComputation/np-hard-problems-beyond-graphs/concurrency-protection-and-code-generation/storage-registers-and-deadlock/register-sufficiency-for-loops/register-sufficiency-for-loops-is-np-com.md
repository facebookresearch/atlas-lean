# REGISTER SUFFICIENCY FOR LOOPS is NP-complete

The decision problem [REGISTER SUFFICIENCY FOR LOOPS](register-sufficiency-for-loops-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REGISTER SUFFICIENCY FOR LOOPS belongs to NP](register-sufficiency-for-loops-mem-np.md), and [SAT reduces to REGISTER SUFFICIENCY FOR LOOPS](sat-dec-poly-many-one-red-register-suffi-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Register Sufficiency For Loops Dec](register-sufficiency-for-loops-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REGISTER SUFFICIENCY FOR LOOPS belongs to NP](register-sufficiency-for-loops-mem-np.md)
- [SAT reduces to REGISTER SUFFICIENCY FOR LOOPS](sat-dec-poly-many-one-red-register-suffi-3.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO3] REGISTER SUFFICIENCY FOR LOOPS.
- M. R. Garey, D. S. Johnson, G. L. Miller, and C. H. Papadimitriou, "The complexity of coloring circular arcs and chords", SIAM Journal on Algebraic and Discrete Methods 1 (1980), 216-227, doi:10.1137/0601025.
