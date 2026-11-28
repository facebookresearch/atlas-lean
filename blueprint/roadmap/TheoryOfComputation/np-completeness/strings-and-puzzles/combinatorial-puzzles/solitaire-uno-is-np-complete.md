# SOLITAIRE UNO is NP-complete

The decision problem [SOLITAIRE UNO](solitaire-uno-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SOLITAIRE UNO belongs to NP](solitaire-uno-mem-np.md), and [SAT reduces to SOLITAIRE UNO](sat-dec-poly-many-one-red-solitaire-uno.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Solitaire Uno Dec](solitaire-uno-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SOLITAIRE UNO belongs to NP](solitaire-uno-mem-np.md)
- [SAT reduces to SOLITAIRE UNO](sat-dec-poly-many-one-red-solitaire-uno.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Demaine, Demaine, Harvey, Uehara, Uno and Uno (2014), Theorem 3.
