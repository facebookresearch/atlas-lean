# EDOL GRAMMAR NON-EMPTINESS is NP-complete

The decision problem [EDOL GRAMMAR NON-EMPTINESS](edol-grammar-non-emptiness-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDOL GRAMMAR NON-EMPTINESS belongs to NP](edol-grammar-non-emptiness-mem-np.md), and [SAT reduces to EDOL GRAMMAR NON-EMPTINESS](sat-dec-poly-many-one-red-edol-grammar-n.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Edol Grammar Non Emptiness Dec](edol-grammar-non-emptiness-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDOL GRAMMAR NON-EMPTINESS belongs to NP](edol-grammar-non-emptiness-mem-np.md)
- [SAT reduces to EDOL GRAMMAR NON-EMPTINESS](sat-dec-poly-many-one-red-edol-grammar-n.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL16], comment; Jones and Skyum (1977, 1979).
