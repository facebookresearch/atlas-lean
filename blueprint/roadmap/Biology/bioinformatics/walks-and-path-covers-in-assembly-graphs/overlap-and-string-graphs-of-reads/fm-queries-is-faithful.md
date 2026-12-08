# The FM-index answers the queries faithfully

For a list `rs` of reads without
repetitions, the queries `fmQueries (bwt (collectionText rs))`, computed by backward search on the
FM-index of the reads alone, answer faithfully for `rs` (`IsFaithful`), with the row identifiers
decoded by `rowRead rs`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 4 (computing `pref`, `suff`, `substr` and `listpref` from the FM-index).
