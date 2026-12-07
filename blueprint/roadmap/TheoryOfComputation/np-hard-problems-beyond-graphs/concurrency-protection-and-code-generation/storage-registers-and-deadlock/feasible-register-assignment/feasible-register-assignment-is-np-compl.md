# FEASIBLE REGISTER ASSIGNMENT is NP-complete

The decision problem [FEASIBLE REGISTER ASSIGNMENT](feasible-register-assignment-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEASIBLE REGISTER ASSIGNMENT belongs to NP](feasible-register-assignment-mem-np.md), and [SAT reduces to FEASIBLE REGISTER ASSIGNMENT](sat-dec-poly-many-one-red-feasible-regis-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Feasible Register Assignment Dec](feasible-register-assignment-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEASIBLE REGISTER ASSIGNMENT belongs to NP](feasible-register-assignment-mem-np.md)
- [SAT reduces to FEASIBLE REGISTER ASSIGNMENT](sat-dec-poly-many-one-red-feasible-regis-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 272, problem [PO2] FEASIBLE REGISTER ASSIGNMENT.
- R. Sethi, "Complete register allocation problems", SIAM Journal on Computing 4 (1975), 226-248, doi:10.1137/0204020.
