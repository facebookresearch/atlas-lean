# INTEGER EXPRESSION MEMBERSHIP is NP-complete

The decision problem [INTEGER EXPRESSION MEMBERSHIP](integer-expression-membership-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGER EXPRESSION MEMBERSHIP belongs to NP](integer-expression-membership-mem-np.md), and [SAT reduces to INTEGER EXPRESSION MEMBERSHIP](sat-dec-poly-many-one-red-integer-expres.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Integer Expression Membership Dec](integer-expression-membership-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGER EXPRESSION MEMBERSHIP belongs to NP](integer-expression-membership-mem-np.md)
- [SAT reduces to INTEGER EXPRESSION MEMBERSHIP](sat-dec-poly-many-one-red-integer-expres.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN18]; Stockmeyer and Meyer (1973); McKenzie and Wagner (2007), Theorem 2.3(i).
