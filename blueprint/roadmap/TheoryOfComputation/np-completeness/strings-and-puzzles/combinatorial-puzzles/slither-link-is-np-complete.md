# SLITHER LINK is NP-complete

The decision problem [SLITHER LINK](slither-link-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SLITHER LINK belongs to NP](slither-link-mem-np.md), and [SAT reduces to SLITHER LINK](sat-dec-poly-many-one-red-slither-link.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Slither Link Dec](slither-link-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SLITHER LINK belongs to NP](slither-link-mem-np.md)
- [SAT reduces to SLITHER LINK](sat-dec-poly-many-one-red-slither-link.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Yato (2000); Yato and Seta (2003); Yato (2003), Theorem 3.3.
