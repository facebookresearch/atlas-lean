# PEG SOLITAIRE (GENERALIZED HI-Q) is NP-complete

The decision problem [PEG SOLITAIRE (GENERALIZED HI-Q)](peg-solitaire-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP](peg-solitaire-mem-np.md), and [SAT reduces to PEG SOLITAIRE (GENERALIZED HI-Q)](sat-dec-poly-many-one-red-peg-solitaire-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Peg Solitaire Dec](peg-solitaire-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP](peg-solitaire-mem-np.md)
- [SAT reduces to PEG SOLITAIRE (GENERALIZED HI-Q)](sat-dec-poly-many-one-red-peg-solitaire-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Uehara and Iwata (1990), as recorded by Demaine and Hearn (2009), Section 5.10.
