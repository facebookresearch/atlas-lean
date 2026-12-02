# Well Formed

An instance (`TspInstance`, as for TRAVELING SALESMAN) is a triple $(m, w, B)$: the number $m$ of cities, a distance matrix $w$ given as a list of rows, each a list of natural numbers, and the bound $B$; an entry beyond the end of a row, or of a missing row, reads as $0$. Well-formedness of an instance: a well-formed TRAVELING SALESMAN instance (`0 < m`, a
symmetric `m × m` distance matrix with zero diagonal) in which the distance between any two
distinct cities is `1` or `2`, and `0 < B`.
