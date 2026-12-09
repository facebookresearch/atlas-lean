# String queries of the FSG algorithm

The FSG algorithm reads its input only through four
queries on a string `ω`: the number `suff ω` of reads with suffix `ω`, the number `pref ω` of
reads with prefix `ω`, the number `substr ω` of occurrences of `ω` in the reads, and the list
`listpref ω` of identifiers (of any type `ι`) of the reads with prefix `ω`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3 (the queries `suff(ω)`, `pref(ω)`, `substr(ω)` and `listpref(ω)`).
