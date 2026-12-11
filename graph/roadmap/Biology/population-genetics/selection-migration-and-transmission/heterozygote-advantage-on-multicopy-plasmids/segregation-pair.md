# Segregation Pair

The probability that the two daughters of a dividing cell receive `j` and `k` mutant copies,
in this order, when replication yields `m` mutant copies among `2n` with probability `R m`: the
first daughter receives `n` of the `2n` copies, drawn uniformly at random, and the second the
others, so this is `R (j + k)` times the hypergeometric probability
`C(j + k, j) C(2n - j - k, n - j) / C(2n, n)`.
