# MATCHING FOR FINITELY PRESENTED ALGEBRAS is NP-complete

The decision problem MATCHING FOR FINITELY PRESENTED ALGEBRAS is NP-complete: it belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [AN17], comment; Kozen (1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MATCHING FOR FINITELY PRESENTED ALGEBRAS belongs to NP](matching-for-finitely-presented-algebras-2-2.md), and [SAT reduces to MATCHING FOR FINITELY PRESENTED ALGEBRAS](sat-dec-poly-many-one-red-matching-for-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MATCHING FOR FINITELY PRESENTED ALGEBRAS](matching-for-finitely-presented-algebras.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MATCHING FOR FINITELY PRESENTED ALGEBRAS belongs to NP](matching-for-finitely-presented-algebras-2-2.md)
- [SAT reduces to MATCHING FOR FINITELY PRESENTED ALGEBRAS](sat-dec-poly-many-one-red-matching-for-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
