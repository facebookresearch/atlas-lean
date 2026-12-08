# BOYCE-CODD NORMAL FORM VIOLATION is NP-complete

The decision problem [BOYCE-CODD NORMAL FORM VIOLATION](boyce-codd-normal-form-violation-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOYCE-CODD NORMAL FORM VIOLATION belongs to NP](boyce-codd-normal-form-violation-mem-np.md), and [SAT reduces to BOYCE-CODD NORMAL FORM VIOLATION](sat-dec-poly-many-one-red-boyce-codd-nor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Boyce Codd Normal Form Violation Dec](boyce-codd-normal-form-violation-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOYCE-CODD NORMAL FORM VIOLATION belongs to NP](boyce-codd-normal-form-violation-mem-np.md)
- [SAT reduces to BOYCE-CODD NORMAL FORM VIOLATION](sat-dec-poly-many-one-red-boyce-codd-nor.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR29] BOYCE-CODD NORMAL FORM VIOLATION, p. 233 (references [Bernstein and Beeri, 1976], [Beeri and Bernstein, 1978]; transformation from HITTING SET).
- C. Beeri and P. A. Bernstein, "Computational problems related to the design of normal form relational schemas", ACM Transactions on Database Systems 4 (1979), 30-59, doi:10.1145/320064.320066.
