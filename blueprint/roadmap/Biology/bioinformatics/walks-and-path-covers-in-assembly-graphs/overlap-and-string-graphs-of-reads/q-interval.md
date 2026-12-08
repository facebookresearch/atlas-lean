# String interval in a list of strings

For a list `L` of strings, such as the suffixes of the
reads in lexicographic order, `qInterval L Q` is the set of indices `i` such that `Q` is a prefix of
`L[i]` (the `Q`-interval `q(Q)`; `mem_qInterval_of_le_of_le` shows that it is an interval when `L`
is sorted).

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (`Q`-interval).
