# NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL is NP-complete

The decision problem [NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL](non-divisibility-of-product-polynomial-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL belongs to NP](non-divisibility-of-product-polynomial-m.md), and [SAT reduces to NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL](sat-dec-poly-many-one-red-non-divisibili-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Non Divisibility Of Product Polynomial Dec](non-divisibility-of-product-polynomial-d.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL belongs to NP](non-divisibility-of-product-polynomial-m.md)
- [SAT reduces to NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL](sat-dec-poly-many-one-red-non-divisibili-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN6] NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL.
- D. A. Plaisted, "Sparse complex polynomials and polynomial reducibility", Journal of Computer and System Sciences 14 (1977), 210-221, doi:10.1016/S0022-0000(77)80013-5.
- D. A. Plaisted, "New NP-hard and NP-complete polynomial and integer divisibility problems", Proc. 18th Annual Symposium on Foundations of Computer Science (1977), 241-253, doi:10.1109/SFCS.1977.17; journal version Theoretical Computer Science 31 (1984), 125-138, doi:10.1016/0304-3975(84)90130-0.
