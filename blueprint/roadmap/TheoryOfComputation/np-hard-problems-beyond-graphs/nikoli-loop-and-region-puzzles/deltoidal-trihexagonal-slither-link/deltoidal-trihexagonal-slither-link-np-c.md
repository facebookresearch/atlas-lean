# DELTOIDAL TRIHEXAGONAL SLITHER LINK is NP-complete

The DELTOIDAL TRIHEXAGONAL SLITHER LINK decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DELTOIDAL TRIHEXAGONAL SLITHER LINK belongs to NP](deltoidal-trihexagonal-slither-link-mem.md), and [SAT reduces to DELTOIDAL TRIHEXAGONAL SLITHER LINK](sat-dec-poly-many-one-red-deltoidal-trih.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DELTOIDAL TRIHEXAGONAL SLITHER LINK as a decision problem](deltoidal-trihexagonal-slither-link-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DELTOIDAL TRIHEXAGONAL SLITHER LINK belongs to NP](deltoidal-trihexagonal-slither-link-mem.md)
- [SAT reduces to DELTOIDAL TRIHEXAGONAL SLITHER LINK](sat-dec-poly-many-one-red-deltoidal-trih.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kölker, "Selected Slither Link variants are NP-complete", Journal of Information Processing 20(3) (2012), 709-712, doi:10.2197/ipsjjip.20.709, Theorem 4.
