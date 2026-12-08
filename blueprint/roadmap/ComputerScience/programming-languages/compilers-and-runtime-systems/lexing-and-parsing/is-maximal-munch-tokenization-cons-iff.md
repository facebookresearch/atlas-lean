# Removing the first token

The list `(p, label) :: ts` fully tokenizes `w` exactly
when `(p, label)` is the maximal-munch first token of `w` and `ts` fully tokenizes the
suffix obtained by dropping `p.length` symbols from `w`.
