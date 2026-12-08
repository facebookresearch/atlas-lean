# CENTER STRING UNDER EDIT DISTANCE is NP-complete

The decision problem CENTER STRING UNDER EDIT DISTANCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CENTER STRING under the edit distance belongs to NP](center-string-edit-distance-mem-np.md), and [SAT reduces to CENTER STRING under the edit distance](sat-dec-poly-many-one-red-center-string.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Center String Edit Distance Dec](center-string-edit-distance-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CENTER STRING under the edit distance belongs to NP](center-string-edit-distance-mem-np.md)
- [SAT reduces to CENTER STRING under the edit distance](sat-dec-poly-many-one-red-center-string.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. Nicolas and E. Rivals, "Complexities of the centre and median string problems", Combinatorial Pattern Matching (CPM 2003), Lecture Notes in Computer Science 2676 (2003), 315-327, doi:10.1007/3-540-44888-8_23 (Definition 2 and Theorem 4: the centre string problem is NP-complete even if the alphabet is binary).
- F. Nicolas and E. Rivals, "Hardness results for the center and median string problems under the weighted and unweighted edit distances", Journal of Discrete Algorithms 3 (2005), 390-415, doi:10.1016/j.jda.2004.08.015 (journal version).
