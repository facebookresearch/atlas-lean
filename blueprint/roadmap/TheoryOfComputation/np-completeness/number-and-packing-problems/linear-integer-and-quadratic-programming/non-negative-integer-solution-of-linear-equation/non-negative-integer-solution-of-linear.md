# NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS is NP-complete

The decision problem [NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS](nonnegative-integer-solution-linear-equa-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP](nonnegative-integer-solution-linear-equa-4.md), and [SAT reduces to NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS](sat-dec-poly-many-one-red-nonnegative-in.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Nonnegative Integer Solution Linear Equations Dec](nonnegative-integer-solution-linear-equa-3.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP](nonnegative-integer-solution-linear-equa-4.md)
- [SAT reduces to NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS](sat-dec-poly-many-one-red-nonnegative-in.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP1], comment; Sahni (1974); Borosh and Treybig (1976).
