# NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS is NP-complete

The decision problem [NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS](nonnegative-integer-solution-linear-equa-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP](nonnegative-integer-solution-linear-equa-4.md), and [SAT reduces to NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS](sat-dec-poly-many-one-red-nonnegative-in.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Nonnegative Integer Solution Linear Equations Dec](nonnegative-integer-solution-linear-equa-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP](nonnegative-integer-solution-linear-equa-4.md)
- [SAT reduces to NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS](sat-dec-poly-many-one-red-nonnegative-in.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP1] INTEGER PROGRAMMING, comment (p. 245): "Also NP-complete are the questions of whether a `y` with non-negative integer entries exists such that `x·y = b` for all `(x, b) ∈ X`, …" [Sahni, 1974].
- S. Sahni, "Computationally related problems", SIAM Journal on Computing 3 (1974), 262-279, doi:10.1137/0203021.
- I. Borosh and L. B. Treybig, "Bounds on positive integral solutions of linear Diophantine equations", Proceedings of the American Mathematical Society 55 (1976), 299-304, doi:10.1090/S0002-9939-1976-0396605-3 (membership in NP).
