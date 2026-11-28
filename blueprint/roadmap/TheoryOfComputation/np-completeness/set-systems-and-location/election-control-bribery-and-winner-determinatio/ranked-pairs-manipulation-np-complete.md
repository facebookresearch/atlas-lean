# RANKED PAIRS MANIPULATION (single manipulator, co-winner) is NP-complete

RANKED PAIRS MANIPULATION (single manipulator, co-winner) is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Xia, Zuckerman, Procaccia, Conitzer and Rosenschein (2009), Theorem 4.1; Xia, Conitzer, Procaccia and Rosenschein (2008), Theorem 2.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RANKED PAIRS MANIPULATION (single manipulator, co-winner) belongs to NP](ranked-pairs-manipulation-mem-np.md), and [SAT reduces to RANKED PAIRS MANIPULATION (single manipulator, co-winner)](sat-dec-poly-many-one-red-ranked-pairs-m.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RANKED PAIRS MANIPULATION (single manipulator, co-winner) as a decision problem](ranked-pairs-manipulation-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RANKED PAIRS MANIPULATION (single manipulator, co-winner) belongs to NP](ranked-pairs-manipulation-mem-np.md)
- [SAT reduces to RANKED PAIRS MANIPULATION (single manipulator, co-winner)](sat-dec-poly-many-one-red-ranked-pairs-m.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
