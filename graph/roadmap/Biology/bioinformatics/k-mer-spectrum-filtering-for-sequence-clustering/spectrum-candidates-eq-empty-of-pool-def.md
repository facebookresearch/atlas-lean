# Spectrum Candidates eq empty of pool deficit

Given a finite pool of labeled DNA centroids, query `q`, natural budget `d` and a positive
`k` among the chosen word lengths, suppose the positive mass of the query spectrum minus the
sum of all centroid spectra exceeds $k d$. Then no label survives the spectrum filter.

## Sources

- Ghodsi, Liu and Pop (2011), Lemma 1 and “Word-based Filter”, for the group-pruning idea (the paper fixes the cluster centre as its query and prunes groups of unclustered sequences, whereas here the query is fixed and the candidate centroids are pooled); emptiness of this multiple-width candidate set is derived here.
