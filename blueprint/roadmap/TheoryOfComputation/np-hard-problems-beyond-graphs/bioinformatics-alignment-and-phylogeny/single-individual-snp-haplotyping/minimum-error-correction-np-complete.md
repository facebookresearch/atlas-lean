# MINIMUM ERROR CORRECTION (single individual SNP haplotyping) is NP-complete

The decision problem MINIMUM ERROR CORRECTION (single individual SNP haplotyping) is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Cilibrasi, van Iersel, Kelk and Tromp (2007), Section II.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM ERROR CORRECTION belongs to NP](minimum-error-correction-mem-np.md), and [SAT reduces to MINIMUM ERROR CORRECTION](sat-dec-poly-many-one-red-minimum-error.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM ERROR CORRECTION (single individual SNP haplotyping)](minimum-error-correction-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM ERROR CORRECTION belongs to NP](minimum-error-correction-mem-np.md)
- [SAT reduces to MINIMUM ERROR CORRECTION](sat-dec-poly-many-one-red-minimum-error.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
