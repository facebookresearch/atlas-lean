# KEMENY SCORE with four voters is NP-complete

The decision problem KEMENY SCORE with four voters is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Dwork, Kumar, Naor and Sivakumar (2001), Theorem 11; Madarasi (2026), Lemma 30.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KEMENY SCORE with four voters belongs to NP](kemeny-score-four-voters-mem-np.md), and [SAT reduces to KEMENY SCORE with four voters](sat-dec-poly-many-one-red-kemeny-score-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem KEMENY SCORE with four voters](kemeny-score-four-voters-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KEMENY SCORE with four voters belongs to NP](kemeny-score-four-voters-mem-np.md)
- [SAT reduces to KEMENY SCORE with four voters](sat-dec-poly-many-one-red-kemeny-score-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
