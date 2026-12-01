# NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL is NP-complete

The decision problem [NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL](non-divisibility-of-product-polynomial-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL belongs to NP](non-divisibility-of-product-polynomial-m.md), and [SAT reduces to NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL](sat-dec-poly-many-one-red-non-divisibili-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Non Divisibility Of Product Polynomial Dec](non-divisibility-of-product-polynomial-d.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL belongs to NP](non-divisibility-of-product-polynomial-m.md)
- [SAT reduces to NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL](sat-dec-poly-many-one-red-non-divisibili-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN6]; Plaisted (1977, 1984).
