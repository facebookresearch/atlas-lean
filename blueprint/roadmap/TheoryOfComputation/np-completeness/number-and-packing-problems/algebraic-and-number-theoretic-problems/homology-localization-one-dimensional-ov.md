# HOMOLOGY LOCALIZATION (one-dimensional, over `Z₂`) is NP-complete

The decision problem [HOMOLOGY LOCALIZATION (one-dimensional, over `Z₂`)](homology-localization-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HOMOLOGY LOCALIZATION (one-dimensional, over `Z₂`) belongs to NP](homology-localization-mem-np.md), and [SAT reduces to HOMOLOGY LOCALIZATION (one-dimensional, over `Z₂`)](sat-dec-poly-many-one-red-homology-local.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Homology Localization Dec](homology-localization-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HOMOLOGY LOCALIZATION (one-dimensional, over `Z₂`) belongs to NP](homology-localization-mem-np.md)
- [SAT reduces to HOMOLOGY LOCALIZATION (one-dimensional, over `Z₂`)](sat-dec-poly-many-one-red-homology-local.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Chen and Freedman (2011).
