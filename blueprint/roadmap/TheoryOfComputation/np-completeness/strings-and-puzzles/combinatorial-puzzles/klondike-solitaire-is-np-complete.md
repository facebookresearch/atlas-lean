# KLONDIKE SOLITAIRE is NP-complete

The decision problem [KLONDIKE SOLITAIRE](klondike-solitaire-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KLONDIKE SOLITAIRE belongs to NP](klondike-solitaire-mem-np.md), and [SAT reduces to KLONDIKE SOLITAIRE](sat-dec-poly-many-one-red-klondike-solit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Klondike Solitaire Dec](klondike-solitaire-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KLONDIKE SOLITAIRE belongs to NP](klondike-solitaire-mem-np.md)
- [SAT reduces to KLONDIKE SOLITAIRE](sat-dec-poly-many-one-red-klondike-solit.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Longpré and McKenzie (2009), Theorem 2.
