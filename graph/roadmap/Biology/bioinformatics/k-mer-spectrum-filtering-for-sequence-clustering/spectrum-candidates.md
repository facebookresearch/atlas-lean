# Spectrum Candidates

Among a finite pool of centroid labels with DNA sequences `seq`, retain those for which,
for each positive `k` in the finite set `widths`, the positive mass of the query spectrum
minus the centroid spectrum is at most `k` times the natural edit budget `d`. Zero, if present,
is ignored. Source: Ghodsi, Liu and Pop (2011), “Word-based Filter”, for the single-width test;
the finite collection of tests on labeled centroids is the formulation used here.
