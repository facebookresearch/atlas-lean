# APPROVAL BRIBERY is NP-complete

The APPROVAL BRIBERY decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [APPROVAL BRIBERY belongs to NP](approval-bribery-mem-np.md), and [SAT reduces to APPROVAL BRIBERY](sat-dec-poly-many-one-red-approval-bribe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [APPROVAL BRIBERY as a decision problem](approval-bribery-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [APPROVAL BRIBERY belongs to NP](approval-bribery-mem-np.md)
- [SAT reduces to APPROVAL BRIBERY](sat-dec-poly-many-one-red-approval-bribe.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Faliszewski, E. Hemaspaandra and L. A. Hemaspaandra, "How hard is bribery in elections?", Journal of Artificial Intelligence Research 35 (2009), 485-532, doi:10.1613/jair.2676, Theorem 4.2 (approval-bribery is NP-complete).
