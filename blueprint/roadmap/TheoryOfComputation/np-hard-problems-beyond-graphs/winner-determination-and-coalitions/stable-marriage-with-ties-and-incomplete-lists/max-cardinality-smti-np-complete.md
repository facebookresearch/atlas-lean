# MAX CARDINALITY SMTI is NP-complete

The decision problem MAX CARDINALITY SMTI is NP-complete: it belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: Manlove, Irving, Iwama, Miyazaki, and Morita (2002), Lemma 2.1; Iwama, Manlove,
Miyazaki, and Morita (1999).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAX CARDINALITY SMTI belongs to NP](max-cardinality-smti-mem-np.md), and [SAT reduces to MAX CARDINALITY SMTI](sat-dec-poly-many-one-red-max-cardinalit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAX CARDINALITY SMTI](max-cardinality-smtidec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAX CARDINALITY SMTI belongs to NP](max-cardinality-smti-mem-np.md)
- [SAT reduces to MAX CARDINALITY SMTI](sat-dec-poly-many-one-red-max-cardinalit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
