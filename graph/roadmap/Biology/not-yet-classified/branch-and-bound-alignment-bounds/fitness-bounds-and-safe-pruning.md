# Fitness bounds and safe pruning

Write $M$, $M_s$ and $G$ for positive match, negative mismatch and negative gap scores.
At every partial alignment, the FOGSAA lower fitness estimate is no larger than the score of a
feasible completion and bounds the optimum from below, while the upper estimate bounds every
completion. Each node has at most three children. Their fitness updates are the exact match,
mismatch and two gap cases; a match or a gap in the shorter suffix has maximal upper fitness.
Strict same-cell dominance and an
upper estimate no larger than a feasible incumbent safely prune the branch. The best-first search
returns a valid alignment with both the Needleman–Wunsch table score and the optimal score.

## Sources

- A. Chakraborty and S. Bandyopadhyay, "FOGSAA: Fast Optimal Global Sequence Alignment Algorithm", Scientific Reports 3 (2013) 1746, equations (1)–(6), Lemmas 1–4, Corollary 1, and "Proof of Correctness of FOGSAA".
