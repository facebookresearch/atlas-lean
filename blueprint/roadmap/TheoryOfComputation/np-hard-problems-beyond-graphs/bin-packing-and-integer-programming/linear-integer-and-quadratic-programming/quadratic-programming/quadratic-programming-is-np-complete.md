# QUADRATIC PROGRAMMING is NP-complete

The decision problem [QUADRATIC PROGRAMMING](quadratic-programming-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC PROGRAMMING belongs to NP](quadratic-programming-mem-np.md), and [SAT reduces to QUADRATIC PROGRAMMING](sat-dec-poly-many-one-red-quadratic-prog.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Programming Dec](quadratic-programming-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUADRATIC PROGRAMMING belongs to NP](quadratic-programming-mem-np.md)
- [SAT reduces to QUADRATIC PROGRAMMING](sat-dec-poly-many-one-red-quadratic-prog.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP2] QUADRATIC PROGRAMMING.
- S. Sahni, "Computationally related problems", SIAM Journal on Computing 3 (1974), 262-279, doi:10.1137/0203021 (NP-hardness).
- S. A. Vavasis, "Quadratic programming is in NP", Information Processing Letters 36 (1990), 73-77, doi:10.1016/0020-0190(90)90100-C (membership in NP).
