# HEXAGONAL SLITHER LINK is NP-complete

The decision problem HEXAGONAL SLITHER LINK belongs to NP, and every decision problem in NP has
a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HEXAGONAL SLITHER LINK belongs to NP](hexagonal-slither-link-mem-np.md), and [SAT reduces to HEXAGONAL SLITHER LINK](sat-dec-poly-many-one-red-hexagonal-slit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HEXAGONAL SLITHER LINK as a decision problem](hexagonal-slither-link-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HEXAGONAL SLITHER LINK belongs to NP](hexagonal-slither-link-mem-np.md)
- [SAT reduces to HEXAGONAL SLITHER LINK](sat-dec-poly-many-one-red-hexagonal-slit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kölker, "Selected Slither Link variants are NP-complete", Journal of Information Processing 20(3) (2012), 709-712, doi:10.2197/ipsjjip.20.709, Theorem 3.
