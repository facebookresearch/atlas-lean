# Omega(n log n) lower bound for segment filtering

This page asks how much time any algorithm needs in the worst case to find all non-dominated segments among $n$ weighted alignment segments, and how the plane-sweep filter compares with that need.

**Problem.** Let the candidate mappings of a query be $n$ weighted intervals $s = ([b_s, e_s], w_s)$ with integer endpoints $b_s \le e_s$ on the query coordinate, weighted by alignment score; segment $s$ covers the integer positions $x$ with $b_s \le x \le e_s$. A segment is *redundant* iff at every position $x \in [b_s, e_s]$ it is covered by some segment of strictly higher score; it is *good* otherwise. Scores need not be distinct. The task, *filtering*, is to output all good segments.

**Algorithm.** The algorithm is the plane-sweep filter of [O(n log n) plane-sweep segment filtering](o-n-log-n-plane-sweep-segment-filtering.md): it sweeps the segment endpoints in increasing order, keeps the segments crossing the sweep line in a height-balanced binary search tree, and marks as good the maximum-score segments of each range on which the set of covering segments does not change.

**Theorem.** In the algebraic decision-tree model, filtering requires $\Omega(n \log n)$ time in the worst case, so the algorithm is asymptotically optimal in that model.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), Section 2.2.3, Theorem 2, <https://doi.org/10.1093/bioinformatics/bty597> (PMC6129286).
