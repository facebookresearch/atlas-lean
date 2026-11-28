# SOLITAIRE CHESS is NP-complete

The decision problem [SOLITAIRE CHESS](solitaire-chess-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SOLITAIRE CHESS belongs to NP](solitaire-chess-mem-np.md), and [SAT reduces to SOLITAIRE CHESS](sat-dec-poly-many-one-red-solitaire-ches.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Solitaire Chess Dec](solitaire-chess-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SOLITAIRE CHESS belongs to NP](solitaire-chess-mem-np.md)
- [SAT reduces to SOLITAIRE CHESS](sat-dec-poly-many-one-red-solitaire-ches.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Maßberg (2015).
