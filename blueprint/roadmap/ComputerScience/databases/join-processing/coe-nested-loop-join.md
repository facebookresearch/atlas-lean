# Nested-loop join computes the occurrence join (bag semantics)

For all lists `r` and
`s` of tuples, the multiset of output tuples of `nestedLoopJoin r s` is `occurrenceJoin r s`:
one output occurrence per compatible pair of input occurrences. Needs `[Fintype A]` and
`[DecidableEq D]`.
