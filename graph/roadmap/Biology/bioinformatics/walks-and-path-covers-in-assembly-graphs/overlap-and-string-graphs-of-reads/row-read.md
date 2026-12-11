# Read at a row of the Burrows–Wheeler matrix

`rowRead rs i` is the read that follows the
separator at the start of the rotation in row `i` of the Burrows–Wheeler matrix of
`collectionText rs`: the letters after that position up to the next `⊥`. It decodes the row
identifiers returned by `fmQueries`, and is not used by the algorithm.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 4 (the reads of the interval `q($ω)`).
