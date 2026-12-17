# Exists median preserving adjacency

A common framed adjacency is retained by some median under block interchange or
transposition. The rows are well formed (`wellFormed`): a nonempty list of permutations of
$1, \dots, n$, where $n$ is the length of the first row. Each permutation $x$ is framed by the
sentinels $0$ and $n + 1$ (`frame x`, the list `0 :: (x ++ [n + 1])`), and an ordered pair
$(a, b)$ is an ordered adjacency of $x$ when $b$ immediately follows $a$ in `frame x`. If an
ordered pair $e$ is an ordered adjacency of every row, then some median $s$ of the rows, a
permutation of $1, \dots, n$ whose total distance to the rows under the chosen move is least
(`IsOptimal`), also has $e$ as an ordered adjacency. The existential is not a claim about
*every* median.

## Sources

- L. Cunha, I. Sau and U. Souza, "On the parameterized complexity of the median and closest problems under some permutation metrics", Algorithms Mol. Biol. 19 (2024), doi:10.1186/s13015-024-00269-z, Lemma 4.1 (not read; unverified).
