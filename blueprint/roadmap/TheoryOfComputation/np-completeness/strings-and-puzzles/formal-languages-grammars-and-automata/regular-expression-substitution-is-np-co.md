# REGULAR EXPRESSION SUBSTITUTION is NP-complete

The decision problem [REGULAR EXPRESSION SUBSTITUTION](regular-expression-substitution-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REGULAR EXPRESSION SUBSTITUTION belongs to NP](regular-expression-substitution-mem-np.md), and [SAT reduces to REGULAR EXPRESSION SUBSTITUTION](sat-dec-poly-many-one-red-regular-expres-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Regular Expression Substitution Dec](regular-expression-substitution-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REGULAR EXPRESSION SUBSTITUTION belongs to NP](regular-expression-substitution-mem-np.md)
- [SAT reduces to REGULAR EXPRESSION SUBSTITUTION](sat-dec-poly-many-one-red-regular-expres-4.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR24]; Aho and Ullman (1977, private communication).
