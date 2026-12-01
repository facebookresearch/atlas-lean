# SLANT is NP-complete

The decision problem SLANT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SLANT belongs to NP](slant-mem-np.md), and [SAT reduces to SLANT](sat-dec-poly-many-one-red-slant.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Slant Dec](slant-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SLANT belongs to NP](slant-mem-np.md)
- [SAT reduces to SLANT](sat-dec-poly-many-one-red-slant.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Lynch and J. Spalding-Jamieson, "Slant/Gokigen Naname is NP-complete, and some variations are in P", arXiv:2502.13536 (2025) (Section 1: the rules; Theorem 7).
