# STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES (identity versus right linear) is NP-complete

The decision problem [STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES (identity versus right linear)](right-linear-monadic-recursion-scheme-in-2-2.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES (identity versus right linear) belongs to NP](right-linear-monadic-recursion-scheme-in-3.md), and [SAT reduces to STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES (identity versus right linear)](sat-dec-poly-many-one-red-right-linear-m.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Right Linear Monadic Recursion Scheme Inequivalence Dec](right-linear-monadic-recursion-scheme-in-2-2.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES (identity versus right linear) belongs to NP](right-linear-monadic-recursion-scheme-in-3.md)
- [SAT reduces to STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES (identity versus right linear)](sat-dec-poly-many-one-red-right-linear-m.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [PO17]; Constable, Hunt and Sahni (1980).
