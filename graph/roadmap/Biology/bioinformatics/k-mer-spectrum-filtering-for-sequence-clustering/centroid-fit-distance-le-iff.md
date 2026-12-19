# Centroid Fit Distance le iff

For DNA sequences `q`, `c` and a natural edit budget `d`, the centroid fitting distance is
at most `d` exactly when some contiguous substring of `c` has unit-cost Levenshtein distance
at most `d` from `q`. Source: Ghodsi, Liu and Pop (2011), Lemma 1, for the substring criterion;
its equivalence with the threshold on the optimal fitting score is derived here.
