# SOLVABILITY OF PEG SOLITAIRE ON GRAPHS is NP-complete

The decision problem SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP](peg-solitaire-on-graphs-mem-np.md), and [SAT reduces to SOLVABILITY OF PEG SOLITAIRE ON GRAPHS](sat-dec-poly-many-one-red-peg-solitaire.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SOLVABILITY OF PEG SOLITAIRE ON GRAPHS as a decision problem](peg-solitaire-on-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP](peg-solitaire-on-graphs-mem-np.md)
- [SAT reduces to SOLVABILITY OF PEG SOLITAIRE ON GRAPHS](sat-dec-poly-many-one-red-peg-solitaire.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. Ito and Y. Takenaga, "Solvability of peg solitaire on graphs is NP-complete", IEICE Transactions on Information and Systems E106-D (2023), 1111-1116, doi:10.1587/transinf.2022EDP7092.
