# NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS is NP-complete

The decision problem [NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS](non-divisibility-of-cyclotomic-type-prod-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS belongs to NP](non-divisibility-of-cyclotomic-type-prod-4.md), and [SAT reduces to NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS](sat-dec-poly-many-one-red-non-divisibili.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Non Divisibility Of Cyclotomic Type Products Dec](non-divisibility-of-cyclotomic-type-prod-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS belongs to NP](non-divisibility-of-cyclotomic-type-prod-4.md)
- [SAT reduces to NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS](sat-dec-poly-many-one-red-non-divisibili.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN6] NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL, comment (p. 250).
- D. A. Plaisted, "Some polynomial and integer divisibility problems are NP-hard", Proc. 17th Annual Symposium on Foundations of Computer Science (1976), 264-267, doi:10.1109/SFCS.1976.29; journal version SIAM Journal on Computing 7 (1978), 458-464, doi:10.1137/0207036.
