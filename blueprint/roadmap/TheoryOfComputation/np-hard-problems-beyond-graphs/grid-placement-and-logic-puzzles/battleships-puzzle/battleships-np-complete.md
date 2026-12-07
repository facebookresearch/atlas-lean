# BATTLESHIPS is NP-complete

The BATTLESHIPS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BATTLESHIPS belongs to NP](battleships-mem-np.md), and [SAT reduces to BATTLESHIPS](sat-dec-poly-many-one-red-battleships.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BATTLESHIPS as a decision problem](battleships-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BATTLESHIPS belongs to NP](battleships-mem-np.md)
- [SAT reduces to BATTLESHIPS](sat-dec-poly-many-one-red-battleships.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Sevenster, "Battleships as decision problem", ICGA Journal 27 (2004), 142-149, doi:10.3233/ICG-2004-27303.
