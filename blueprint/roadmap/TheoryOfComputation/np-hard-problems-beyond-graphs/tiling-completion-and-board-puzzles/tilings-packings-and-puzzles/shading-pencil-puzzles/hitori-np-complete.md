# HITORI is NP-complete

The decision problem HITORI belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HITORI belongs to NP](hitori-mem-np.md), and [SAT reduces to HITORI](sat-dec-poly-many-one-red-hitori.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Hitori Dec](hitori-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HITORI belongs to NP](hitori-mem-np.md)
- [SAT reduces to HITORI](sat-dec-poly-many-one-red-hitori.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. A. Hearn and E. D. Demaine, *Games, Puzzles, and Computation*, A K Peters (2009), Section 9.2 "Hitori", pp. 112-115, doi:10.1201/b10581.
- puzzle rules: M. L. Pacheco, F. Somenzi, D. Srinivas and A. Trivedi, "Explaining Hitori puzzles: neurosymbolic proof staging for sequential decisions", arXiv:2508.14294 (2025), Section 1.
