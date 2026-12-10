# BOSS matrix of order `K`

A list `M` of rows `(β, a)` is a BOSS matrix of order `K` when
every label `β` has length `K` and the rows are strictly increasing for `RowLT`: sorted in the
right-to-left lexicographic order of their labels, ties broken by the last character. Row `t` of
the matrix is `M[t]`, counted from `0`. The dummy `$`-padded `(K + 1)`-tuples that the source adds
are not part of this predicate: theorems that need them assume `HasTargets` or `HasSources`.

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, arXiv:1411.2718 (2014), Section 3.
