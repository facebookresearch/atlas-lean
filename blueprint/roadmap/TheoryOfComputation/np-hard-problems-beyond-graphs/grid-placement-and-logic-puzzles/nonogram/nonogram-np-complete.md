# NONOGRAM is NP-complete

The NONOGRAM decision problem belongs to NP, and every decision
problem in NP reduces to NONOGRAM by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NONOGRAM belongs to NP](nonogram-mem-np.md), and [SAT reduces to NONOGRAM](sat-dec-poly-many-one-red-nonogram.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The NONOGRAM decision problem](nonogram-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NONOGRAM belongs to NP](nonogram-mem-np.md)
- [SAT reduces to NONOGRAM](sat-dec-poly-many-one-red-nonogram.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Nobuhisa Ueda and Tadaaki Nagao, "NP-completeness results for nonogram via parsimonious reductions" (1996).
