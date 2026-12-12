# Centroid Fit Distance

For DNA query `q` and centroid sequence `c`, take the natural part of the negated fitting
score of all of `q` against a contiguous substring of `c`, including the empty substring.
Matches score zero, mismatches and gaps score minus one, and the flanks of `c` are free.

## Sources

- Ghodsi, Liu and Pop (2011), “Word-based Filter”, for the substring edit cost; its expression using the Needleman–Wunsch fitting score is derived here.
