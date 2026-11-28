# UNIFICATION FOR FINITELY PRESENTED ALGEBRAS is NP-complete

The decision problem [UNIFICATION FOR FINITELY PRESENTED ALGEBRAS](unification-for-finitely-presented-algeb-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIFICATION FOR FINITELY PRESENTED ALGEBRAS belongs to NP](unification-for-finitely-presented-algeb-4.md), and [SAT reduces to UNIFICATION FOR FINITELY PRESENTED ALGEBRAS](sat-dec-poly-many-one-red-unification-fo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unification For Finitely Presented Algebras Dec](unification-for-finitely-presented-algeb-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIFICATION FOR FINITELY PRESENTED ALGEBRAS belongs to NP](unification-for-finitely-presented-algeb-4.md)
- [SAT reduces to UNIFICATION FOR FINITELY PRESENTED ALGEBRAS](sat-dec-poly-many-one-red-unification-fo.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AN17]; Kozen (1977); Gallier, Narendran, Plaisted, and Snyder (1990).
