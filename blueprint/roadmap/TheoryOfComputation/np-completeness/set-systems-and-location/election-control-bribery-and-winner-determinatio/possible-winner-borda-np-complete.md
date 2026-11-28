# POSSIBLE WINNER for Borda is NP-complete

POSSIBLE WINNER for Borda is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Xia and Conitzer (2011), Theorem 1; Betzler and Dorn (2010).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POSSIBLE WINNER for Borda belongs to NP](possible-winner-borda-mem-np.md), and [SAT reduces to POSSIBLE WINNER for Borda](sat-dec-poly-many-one-red-possible-winne.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POSSIBLE WINNER for Borda as a decision problem](possible-winner-borda-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POSSIBLE WINNER for Borda belongs to NP](possible-winner-borda-mem-np.md)
- [SAT reduces to POSSIBLE WINNER for Borda](sat-dec-poly-many-one-red-possible-winne.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
