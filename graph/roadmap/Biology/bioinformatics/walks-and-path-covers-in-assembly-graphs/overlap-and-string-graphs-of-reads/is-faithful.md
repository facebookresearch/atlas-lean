# Faithful string queries

The queries `Q` answer for the list of reads `rs`, with read
identifiers decoded by `dec`: on every nonempty string `ω`, `suff`, `pref` and `substr` count the
reads with suffix `ω`, the reads with prefix `ω` and the occurrences of `ω` in the reads (the
offsets `StringMatching.occurrences ω r` of each read `r`), the
identifiers in `listpref ω` decode, without repetition, to the reads with prefix `ω`, and
identifiers returned by two queries that decode to the same read are equal.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3 (the queries `suff(ω)`, `pref(ω)`, `substr(ω)` and `listpref(ω)`).
