# Is Candidate iff is Closed Optimal

A candidate is exactly a segment whose optimal folding is closed: `V(i, j) < V(i, k) +
W(k + 1, j)` for all `k` iff `V(i, j) < W(i, k) + W(k + 1, j)` for all `k` (the source obtains
Definition 3 from the second condition by Lemma 1).

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected time", the note after Definition 3.
